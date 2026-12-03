/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082F02U : Rat := ((982696198661767162909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082F02LogArgument : Rat := ((966323931163391378429877617868626945342281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082F02AtanArgument : Rat := ((982696198661767162909 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082F02U_exact : q11EdgeS001G031082X + frequencyEdge 2 = q11EdgeS001G031082F02U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 2 + (5 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (982696198661767162909 : Int) * 200602689021094205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G031082X + frequencyEdge 2) = N3.frac (982696198661767162909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082F02U = N3.frac (982696198661767162909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (982696198661767162909 : Int) * 200602689021094205000 = (982696198661767162909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X + frequencyEdge 2) = q11EdgeS001G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082F02LogArgument_exact : q11EdgeS001G031082F02U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082F02LogArgument := by
  have hBridge1 : q11EdgeS001G031082F02U = N3.frac (982696198661767162909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982696198661767162909 : Int) * (982696198661767162909 : Int) * (40241438842493829491079455484582025000000 : Int) = (965691818864287354341777617868626945342281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082F02U * q11EdgeS001G031082F02U) = N3.frac (965691818864287354341777617868626945342281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02U ^ 2) = (q11EdgeS001G031082F02U * q11EdgeS001G031082F02U) := pow_two q11EdgeS001G031082F02U
  have hBridge8 : (q11EdgeS001G031082F02U ^ 2) = N3.frac (965691818864287354341777617868626945342281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((965691818864287354341777617868626945342281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082F02U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082F02LogArgument = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 = (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082F02U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082F02AtanArgument_exact : q11EdgeS001G031082F02U / q11EdgeS001G031082Y = q11EdgeS001G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G031082F02U = N3.frac (982696198661767162909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (982696198661767162909 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (982696198661767162909 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082F02U / q11EdgeS001G031082Y) = N3.frac (982696198661767162909) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082F02AtanArgument = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982696198661767162909 : Int) * 25141843590000000000 = (982696198661767162909 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082F02U / q11EdgeS001G031082Y) = q11EdgeS001G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082F02LogK : Int := 5
def q11EdgeS001G031082F02LogDown : Rat := ((825085742671 : Rat) / 1099511627776)
def q11EdgeS001G031082F02LogUp : Rat := ((51567858917 : Rat) / 68719476736)
def q11EdgeS001G031082F02LogY : Rat := ((-274425885105 : Rat) / 1924597370447)
theorem q11EdgeS001G031082F02LogK_exact : logRed q11EdgeS001G031082F02LogArgument = q11EdgeS001G031082F02LogK := by
  have hBridge1 : q11EdgeS001G031082F02LogArgument = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16780841327609426591911870388091355335879 : Int) * 966323931163391378429877617868626945342281 + (402960953344473624777563552104138172125015 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082F02LogArgument.num = (966323931163391378429877617868626945342281 : Int) ∧ q11EdgeS001G031082F02LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-16780841327609426591911870388091355335879) (402960953344473624777563552104138172125015) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 966323931163391378429877617868626945342281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (966323931163391378429877617868626945342281 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 966323931163391378429877617868626945342281 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1287726042959802543714542575506624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (966323931163391378429877617868626945342281 : Int) * 1 * (1287726042959802543714542575506624800000000 : Int) = (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082F02LogArgument / pow2z (5 : Int)) = N3.frac (966323931163391378429877617868626945342281) (1287726042959802543714542575506624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1287726042959802543714542575506624800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287726042959802543714542575506624799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (966323931163391378429877617868626945342281 : Int) * 3 ≤ (4 : Int) * 1287726042959802543714542575506624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2251932378349036039568537448420618363973157 rfl
  have hBridge42 : (q11EdgeS001G031082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1287726042959802543714542575506624800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287726042959802543714542575506624799999999 rfl
  have hInt45 : (2 : Int) * 1287726042959802543714542575506624800000000 ≤ (966323931163391378429877617868626945342281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323519707570569047860547702592631236026843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 966323931163391378429877617868626945342281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G031082F02LogDown_exact : rdn (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK) = q11EdgeS001G031082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogArgument = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287726042959802543714542575506624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966323931163391378429877617868626945342281 : Int) * 1 * (1287726042959802543714542575506624800000000 : Int) = (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK) = N3.frac (966323931163391378429877617868626945342281) (1287726042959802543714542575506624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287726042959802543714542575506624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825085742671 : Int) * 1287726042959802543714542575506624800000000 ≤ (966323931163391378429877617868626945342281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87095137770850760270699206839122986797056 rfl
  have hInt18 : (966323931163391378429877617868626945342281 : Int) * 1099511627776 < ((825085742671 : Int)+1) * 1287726042959802543714542575506624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200630905188951783443843368667501813202943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK)) = N3.frac (825085742671) 1099511627776 := root129_rdn_cert (825085742671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F02LogDown = N3.frac (825085742671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825085742671 : Int) * 1099511627776 = (825085742671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK)) = q11EdgeS001G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F02LogUp_exact : rup (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK) = q11EdgeS001G031082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogArgument = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287726042959802543714542575506624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966323931163391378429877617868626945342281 : Int) * 1 * (1287726042959802543714542575506624800000000 : Int) = (966323931163391378429877617868626945342281 : Int) * 40241438842493829491079455484582025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK) = N3.frac (966323931163391378429877617868626945342281) (1287726042959802543714542575506624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287726042959802543714542575506624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825085742672 : Int)-1) * 1287726042959802543714542575506624800000000 < (966323931163391378429877617868626945342281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87095137770850760270699206839122986797055 rfl
  have hInt18 : (966323931163391378429877617868626945342281 : Int) * 1099511627776 ≤ (825085742672 : Int) * 1287726042959802543714542575506624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1200630905188951783443843368667501813202944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK)) = N3.frac (825085742672) 1099511627776 := root129_rup_cert (825085742672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F02LogUp = N3.frac (51567858917) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825085742672 : Int) * 68719476736 = (51567858917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082F02LogArgument / pow2z q11EdgeS001G031082F02LogK)) = q11EdgeS001G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F02LogY_exact : logCoordinate q11EdgeS001G031082F02LogDown = q11EdgeS001G031082F02LogY := by
  have hBridge1 : q11EdgeS001G031082F02LogDown = N3.frac (825085742671) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825085742671 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274425885105 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082F02LogDown - (1 : Rat)) = N3.frac (-274425885105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825085742671 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924597370447 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082F02LogDown + (1 : Rat)) = N3.frac (1924597370447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274425885105 : Int) * 1099511627776 * (1924597370447 : Int) = (-274425885105 : Int) * 1099511627776 * (1924597370447 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082F02LogDown - (1 : Rat)) / (q11EdgeS001G031082F02LogDown + (1 : Rat))) = N3.frac (-274425885105) (1924597370447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082F02LogDown = ((q11EdgeS001G031082F02LogDown - (1 : Rat)) / (q11EdgeS001G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082F02LogDown = N3.frac (-274425885105) (1924597370447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt23 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274425885105 : Int) * 1924597370447 = (-274425885105 : Int) * 1924597370447 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082F02LogDown = q11EdgeS001G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082F02LogH0 : Rat := ((54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748 : Rat) / 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773)
def q11EdgeS001G031082F02LogH1 : Rat := ((14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717 : Rat) / 43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391)
def q11EdgeS001G031082F02LogH2 : Rat := ((3970924984739287328390918314292690090339251209668877479515270588079390707808 : Rat) / 19565910293872249202615671182102761339712242976820664839678449874184301269665)
def q11EdgeS001G031082F02LogH3 : Rat := ((153348183273641275211052945534465790827588730729591 : Rat) / 1056453235498472709850968170773878697928713505089037)
def q11EdgeS001G031082F02LogH4 : Rat := ((41422611519387540386527124 : Rat) / 366703428794819187949001091)
def q11EdgeS001G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F02LogP1 : Rat := ((75309566415662660861025 : Rat) / 3704075038331506948979809)
def q11EdgeS001G031082F02LogP2 : Rat := ((5671530793715105356473405764367484394364050625 : Rat) / 13720171889590554673389197023037385687385889676481)
def q11EdgeS001G031082F02LogP3 : Rat := ((427120524987763692911149254966946163085165477705142291819469189390625 : Rat) / 50820546217849997928871873200266912570681150589144583999164804868011172129)
def q11EdgeS001G031082F02LogP4 : Rat := ((32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625 : Rat) / 188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361)
def q11EdgeS001G031082F02LogP5 : Rat := ((2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625 : Rat) / 697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049)
def q11EdgeS001G031082F02LogP6 : Rat := ((182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625 : Rat) / 2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641)
theorem q11EdgeS001G031082F02LogH6_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 6 0 = q11EdgeS001G031082F02LogH6 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082F02LogH5_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 5 1 = q11EdgeS001G031082F02LogH5 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3704075038331506948979809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH6)) = q11EdgeS001G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 5 0 q11EdgeS001G031082F02LogH6 q11EdgeS001G031082F02LogH5 q11EdgeS001G031082F02LogH6_exact hBridge32
theorem q11EdgeS001G031082F02LogH4_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 4 2 = q11EdgeS001G031082F02LogH4 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH4 = N3.frac (41422611519387540386527124) (366703428794819187949001091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40744825421646576438777899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (1 : Int) * (40744825421646576438777899 : Int) = (75309566415662660861025 : Int) * 3704075038331506948979809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH5) = N3.frac (75309566415662660861025) (40744825421646576438777899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40744825421646576438777899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366703428794819187949001091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40744825421646576438777899 + (75309566415662660861025 : Int) * 9) * (366703428794819187949001091 : Int) = (41422611519387540386527124 : Int) * 9 * 40744825421646576438777899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH5)) = N3.frac (41422611519387540386527124) (366703428794819187949001091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366703428794819187949001091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366703428794819187949001091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41422611519387540386527124 : Int) * 366703428794819187949001091 = (41422611519387540386527124 : Int) * 366703428794819187949001091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH5)) = q11EdgeS001G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 4 1 q11EdgeS001G031082F02LogH5 q11EdgeS001G031082F02LogH4 q11EdgeS001G031082F02LogH5_exact hBridge32
theorem q11EdgeS001G031082F02LogH3_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 3 3 = q11EdgeS001G031082F02LogH3 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH3 = N3.frac (153348183273641275211052945534465790827588730729591) (1056453235498472709850968170773878697928713505089037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH4 = N3.frac (41422611519387540386527124) (366703428794819187949001091) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366703428794819187949001091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150921890785496101407281167253411242561244786441291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (41422611519387540386527124 : Int) * (150921890785496101407281167253411242561244786441291 : Int) = (346613212592167686253111183007792609477706326900 : Int) * 3704075038331506948979809 * 366703428794819187949001091 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH4) = N3.frac (346613212592167686253111183007792609477706326900) (150921890785496101407281167253411242561244786441291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150921890785496101407281167253411242561244786441291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1056453235498472709850968170773878697928713505089037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150921890785496101407281167253411242561244786441291 + (346613212592167686253111183007792609477706326900 : Int) * 7) * (1056453235498472709850968170773878697928713505089037 : Int) = (153348183273641275211052945534465790827588730729591 : Int) * 7 * 150921890785496101407281167253411242561244786441291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH4)) = N3.frac (153348183273641275211052945534465790827588730729591) (1056453235498472709850968170773878697928713505089037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1056453235498472709850968170773878697928713505089037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1056453235498472709850968170773878697928713505089037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153348183273641275211052945534465790827588730729591 : Int) * 1056453235498472709850968170773878697928713505089037 = (153348183273641275211052945534465790827588730729591 : Int) * 1056453235498472709850968170773878697928713505089037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH4)) = q11EdgeS001G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 3 2 q11EdgeS001G031082F02LogH4 q11EdgeS001G031082F02LogH3 q11EdgeS001G031082F02LogH4_exact hBridge32
theorem q11EdgeS001G031082F02LogH2_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 2 4 = q11EdgeS001G031082F02LogH2 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH2 = N3.frac (3970924984739287328390918314292690090339251209668877479515270588079390707808) (19565910293872249202615671182102761339712242976820664839678449874184301269665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH3 = N3.frac (153348183273641275211052945534465790827588730729591) (1056453235498472709850968170773878697928713505089037) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1056453235498472709850968170773878697928713505089037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3913182058774449840523134236420552267942448595364132967935689974836860253933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (153348183273641275211052945534465790827588730729591 : Int) * (3913182058774449840523134236420552267942448595364132967935689974836860253933 : Int) = (11548585192967497573556815574427564479360522860948902315916122648506090775 : Int) * 3704075038331506948979809 * 1056453235498472709850968170773878697928713505089037 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH3) = N3.frac (11548585192967497573556815574427564479360522860948902315916122648506090775) (3913182058774449840523134236420552267942448595364132967935689974836860253933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3913182058774449840523134236420552267942448595364132967935689974836860253933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19565910293872249202615671182102761339712242976820664839678449874184301269665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3913182058774449840523134236420552267942448595364132967935689974836860253933 + (11548585192967497573556815574427564479360522860948902315916122648506090775 : Int) * 5) * (19565910293872249202615671182102761339712242976820664839678449874184301269665 : Int) = (3970924984739287328390918314292690090339251209668877479515270588079390707808 : Int) * 5 * 3913182058774449840523134236420552267942448595364132967935689974836860253933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH3)) = N3.frac (3970924984739287328390918314292690090339251209668877479515270588079390707808) (19565910293872249202615671182102761339712242976820664839678449874184301269665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19565910293872249202615671182102761339712242976820664839678449874184301269665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19565910293872249202615671182102761339712242976820664839678449874184301269665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3970924984739287328390918314292690090339251209668877479515270588079390707808 : Int) * 19565910293872249202615671182102761339712242976820664839678449874184301269665 = (3970924984739287328390918314292690090339251209668877479515270588079390707808 : Int) * 19565910293872249202615671182102761339712242976820664839678449874184301269665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH3)) = q11EdgeS001G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 2 3 q11EdgeS001G031082F02LogH3 q11EdgeS001G031082F02LogH2 q11EdgeS001G031082F02LogH3_exact hBridge32
theorem q11EdgeS001G031082F02LogH1_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 1 5 = q11EdgeS001G031082F02LogH1 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH1 = N3.frac (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717) (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH2 = N3.frac (3970924984739287328390918314292690090339251209668877479515270588079390707808) (19565910293872249202615671182102761339712242976820664839678449874184301269665) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19565910293872249202615671182102761339712242976820664839678449874184301269665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (3970924984739287328390918314292690090339251209668877479515270588079390707808 : Int) * (14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797 : Int) = (59809727773967519417335359799848317193071164887011022388601204703076360561986596443162686694076640 : Int) * 3704075038331506948979809 * 19565910293872249202615671182102761339712242976820664839678449874184301269665 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH2) = N3.frac (59809727773967519417335359799848317193071164887011022388601204703076360561986596443162686694076640) (14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797 + (59809727773967519417335359799848317193071164887011022388601204703076360561986596443162686694076640 : Int) * 3) * (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 : Int) = (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717 : Int) * 3 * 14494719984353135571571667873485204003763130822559511717639916909741740391900031423692763035029838797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH2)) = N3.frac (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717) (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717 : Int) * 43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 = (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717 : Int) * 43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH2)) = q11EdgeS001G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 1 4 q11EdgeS001G031082F02LogH2 q11EdgeS001G031082F02LogH1 q11EdgeS001G031082F02LogH2_exact hBridge32
theorem q11EdgeS001G031082F02LogH0_exact : hsum (q11EdgeS001G031082F02LogY ^ 2) 0 6 = q11EdgeS001G031082F02LogH0 := by
  have hBridge1 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt2 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge6 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge8 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F02LogH0 = N3.frac (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748) (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F02LogH1 = N3.frac (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717) (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391) := rfl
  have hInt19 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75309566415662660861025 : Int) * (14674149167675038129823673952884748955342344317220544784805720523850969473585991213022251095112068717 : Int) * (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) = (368367937112121413165958064552862747935334540481618857610899891534934036410947463650284371883916076671375350726625395684975 : Int) * 3704075038331506948979809 * 43484159953059406714715003620455612011289392467678535152919750729225221175700094271078289105089516391 := rfl
  have hBridge23 : ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH1) = N3.frac (368367937112121413165958064552862747935334540481618857610899891534934036410947463650284371883916076671375350726625395684975) (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 + (368367937112121413165958064552862747935334540481618857610899891534934036410947463650284371883916076671375350726625395684975 : Int) * 1) * (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) = (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748 : Int) * 1 * 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH1)) = N3.frac (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748) (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748 : Int) * 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 = (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748 : Int) * 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F02LogY ^ 2) * q11EdgeS001G031082F02LogH1)) = q11EdgeS001G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 0 5 q11EdgeS001G031082F02LogH1 q11EdgeS001G031082F02LogH0 q11EdgeS001G031082F02LogH1_exact hBridge32
theorem q11EdgeS001G031082F02LogP0_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F02LogP0 := by
  have hBridge1 : q11EdgeS001G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082F02LogP1_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F02LogP1 := by
  have hBridge1 : q11EdgeS001G031082F02LogP1 = N3.frac (75309566415662660861025) (3704075038331506948979809) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75309566415662660861025 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP0 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75309566415662660861025 : Int) * 3704075038331506948979809 = (75309566415662660861025 : Int) * 3704075038331506948979809 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP0 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 0 q11EdgeS001G031082F02LogP0 q11EdgeS001G031082F02LogP1 q11EdgeS001G031082F02LogP0_exact hBridge19
theorem q11EdgeS001G031082F02LogP2_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F02LogP2 := by
  have hBridge1 : q11EdgeS001G031082F02LogP2 = N3.frac (5671530793715105356473405764367484394364050625) (13720171889590554673389197023037385687385889676481) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP1 = N3.frac (75309566415662660861025) (3704075038331506948979809) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13720171889590554673389197023037385687385889676481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75309566415662660861025 : Int) * (75309566415662660861025 : Int) * (13720171889590554673389197023037385687385889676481 : Int) = (5671530793715105356473405764367484394364050625 : Int) * 3704075038331506948979809 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP1 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (5671530793715105356473405764367484394364050625) (13720171889590554673389197023037385687385889676481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13720171889590554673389197023037385687385889676481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13720171889590554673389197023037385687385889676481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5671530793715105356473405764367484394364050625 : Int) * 13720171889590554673389197023037385687385889676481 = (5671530793715105356473405764367484394364050625 : Int) * 13720171889590554673389197023037385687385889676481 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP1 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 1 q11EdgeS001G031082F02LogP1 q11EdgeS001G031082F02LogP2 q11EdgeS001G031082F02LogP1_exact hBridge19
theorem q11EdgeS001G031082F02LogP3_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F02LogP3 := by
  have hBridge1 : q11EdgeS001G031082F02LogP3 = N3.frac (427120524987763692911149254966946163085165477705142291819469189390625) (50820546217849997928871873200266912570681150589144583999164804868011172129) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP2 = N3.frac (5671530793715105356473405764367484394364050625) (13720171889590554673389197023037385687385889676481) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (13720171889590554673389197023037385687385889676481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50820546217849997928871873200266912570681150589144583999164804868011172129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5671530793715105356473405764367484394364050625 : Int) * (75309566415662660861025 : Int) * (50820546217849997928871873200266912570681150589144583999164804868011172129 : Int) = (427120524987763692911149254966946163085165477705142291819469189390625 : Int) * 13720171889590554673389197023037385687385889676481 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP2 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (427120524987763692911149254966946163085165477705142291819469189390625) (50820546217849997928871873200266912570681150589144583999164804868011172129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50820546217849997928871873200266912570681150589144583999164804868011172129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50820546217849997928871873200266912570681150589144583999164804868011172129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427120524987763692911149254966946163085165477705142291819469189390625 : Int) * 50820546217849997928871873200266912570681150589144583999164804868011172129 = (427120524987763692911149254966946163085165477705142291819469189390625 : Int) * 50820546217849997928871873200266912570681150589144583999164804868011172129 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP2 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 2 q11EdgeS001G031082F02LogP2 q11EdgeS001G031082F02LogP3 q11EdgeS001G031082F02LogP2_exact hBridge19
theorem q11EdgeS001G031082F02LogP4_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F02LogP4 := by
  have hBridge1 : q11EdgeS001G031082F02LogP4 = N3.frac (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625) (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP3 = N3.frac (427120524987763692911149254966946163085165477705142291819469189390625) (50820546217849997928871873200266912570681150589144583999164804868011172129) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (50820546217849997928871873200266912570681150589144583999164804868011172129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427120524987763692911149254966946163085165477705142291819469189390625 : Int) * (75309566415662660861025 : Int) * (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 : Int) = (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625 : Int) * 50820546217849997928871873200266912570681150589144583999164804868011172129 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP3 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625) (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625 : Int) * 188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 = (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625 : Int) * 188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP3 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 3 q11EdgeS001G031082F02LogP3 q11EdgeS001G031082F02LogP4 q11EdgeS001G031082F02LogP3_exact hBridge19
theorem q11EdgeS001G031082F02LogP5_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F02LogP5 := by
  have hBridge1 : q11EdgeS001G031082F02LogP5 = N3.frac (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625) (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP4 = N3.frac (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625) (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32166261544058692948467701027244736552710374646845451038664321140626718082759425357562890625 : Int) * (75309566415662660861025 : Int) * (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 : Int) = (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625 : Int) * 188243116679910851578852829525781870178741958734539113216102817009632992102597810697308610844543361 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP4 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625) (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625 : Int) * 697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 = (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625 : Int) * 697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP4 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 4 q11EdgeS001G031082F02LogP4 q11EdgeS001G031082F02LogP5 q11EdgeS001G031082F02LogP4_exact hBridge19
theorem q11EdgeS001G031082F02LogP6_exact : (q11EdgeS001G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F02LogP6 := by
  have hBridge1 : q11EdgeS001G031082F02LogP6 = N3.frac (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625) (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641) := rfl
  have hBridge2 : q11EdgeS001G031082F02LogP5 = N3.frac (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625) (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049) := rfl
  have hBridge3 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hInt4 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge8 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge10 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge9.trans hBridge8
  have hInt11 : (697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2422427210095863907831461782436018914592636381833558012397850362716302159790047221545458932078195202972150400390625 : Int) * (75309566415662660861025 : Int) * (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 : Int) = (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625 : Int) * 697266629631783122675559093752131257193915134733346167356014327581490114890706090400781994666529949685436242741753413998049 * 3704075038331506948979809 := rfl
  have hBridge15 : (q11EdgeS001G031082F02LogP5 * (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625) (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625 : Int) * 2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 = (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625 : Int) * 2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 := rfl
  have hBridge19 : (q11EdgeS001G031082F02LogP5 * (q11EdgeS001G031082F02LogY ^ 2)) = q11EdgeS001G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02LogY ^ 2) 5 q11EdgeS001G031082F02LogP5 q11EdgeS001G031082F02LogP6 q11EdgeS001G031082F02LogP5_exact hBridge19
def q11EdgeS001G031082F02LogPositive : QI := ⟨((1747454835403 : Rat) / 549755813888), ((1747454835427 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F02LogPositive_exact : logPos q11EdgeS001G031082F02LogArgument q11EdgeS001G031082F02LogK = q11EdgeS001G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082F02LogArgument q11EdgeS001G031082F02LogK q11EdgeS001G031082F02LogDown q11EdgeS001G031082F02LogUp q11EdgeS001G031082F02LogY q11EdgeS001G031082F02LogH0 q11EdgeS001G031082F02LogP6 q11EdgeS001G031082F02LogPositive
    q11EdgeS001G031082F02LogDown_exact q11EdgeS001G031082F02LogUp_exact q11EdgeS001G031082F02LogY_exact q11EdgeS001G031082F02LogH0_exact q11EdgeS001G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02LogDown = N3.frac (825085742671) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082F02LogUp = N3.frac (51567858917) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G031082F02LogY = N3.frac (-274425885105) (1924597370447) := rfl
  have hBridge7 : q11EdgeS001G031082F02LogH0 = N3.frac (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748) (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773) := rfl
  have hBridge8 : q11EdgeS001G031082F02LogP6 = N3.frac (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625) (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825085742671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825085742670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924597370447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924597370446 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274425885105 : Int) * 1 < (0 : Int) * 1924597370447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274425885104 rfl
  have hBridge16 : q11EdgeS001G031082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082F02LogY) = N3.frac (274425885105) (1924597370447) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274425885105) (1924597370447))
  have hInt18 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274425885105 : Int) * (54057898418759421859184008283466969551866799914949273744024003115309672882995316424510497961206722202449966041841638273534748 : Int) * (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) = (-14834886620484234279764656146252074857303131771723893168380724259284134357084006813365837319368452694283186930509585047458017316873128540 : Int) * 1924597370447 * 53689530481647300446018050218914106803931465374467654886413103223774738846584368960860213589322806125778590691115012877849773 := rfl
  have hBridge22 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0) = N3.frac (-14834886620484234279764656146252074857303131771723893168380724259284134357084006813365837319368452694283186930509585047458017316873128540) (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14834886620484234279764656146252074857303131771723893168380724259284134357084006813365837319368452694283186930509585047458017316873128540 : Int) * (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) = (-29669773240968468559529312292504149714606263543447786336761448518568268714168013626731674638736905388566373861019170094916034633746257080 : Int) * 1 * 103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) = N3.frac (-29669773240968468559529312292504149714606263543447786336761448518568268714168013626731674638736905388566373861019170094916034633746257080) (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4970711359333111480757831131449660740470693606647544925967135770972845386968453499182803782602884151833103167380398313100491241602720899986108455874184431680527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274425885105 : Int) * (182431942865822869184447423480854464642043795783556778972341871514950044452133197033974498212052538358675279799416165204278025058837890625 : Int) * (4970711359333111480757831131449660740470693606647544925967135770972845386968453499182803782602884151833103167380398313100491241602720899986108455874184431680527 : Int) = (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 1924597370447 * 2582727917880627729146897117770143128080570757714134150182756305980587159482157579220987579698865900303973765663268073492696507608490372760466392641 := rfl
  have hBridge32 : ((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) = N3.frac (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625) (4970711359333111480757831131449660740470693606647544925967135770972845386968453499182803782602884151833103167380398313100491241602720899986108455874184431680527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924597370447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274425885105 : Int) * (-274425885105 : Int) * (3704075038331506948979809 : Int) = (75309566415662660861025 : Int) * 1924597370447 * 1924597370447 := rfl
  have hBridge37 : (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) = N3.frac (75309566415662660861025) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082F02LogY ^ 2) = (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogY) := pow_two q11EdgeS001G031082F02LogY
  have hBridge39 : (q11EdgeS001G031082F02LogY ^ 2) = N3.frac (75309566415662660861025) (3704075038331506948979809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3704075038331506948979809 - (75309566415662660861025 : Int) * 1) * (3704075038331506948979809 : Int) = (3628765471915844288118784 : Int) * 1 * 3704075038331506948979809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2)) = N3.frac (3628765471915844288118784) (3704075038331506948979809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4970711359333111480757831131449660740470693606647544925967135770972845386968453499182803782602884151833103167380398313100491241602720899986108455874184431680527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3704075038331506948979809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4869649120211355613540517990571832527513809519441947409089937676721230565208578205298757875762834465939615350400289937299623178753820614053256497563027690749952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3628765471915844288118784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 3704075038331506948979809 * (4869649120211355613540517990571832527513809519441947409089937676721230565208578205298757875762834465939615350400289937299623178753820614053256497563027690749952 : Int) = (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 4970711359333111480757831131449660740470693606647544925967135770972845386968453499182803782602884151833103167380398313100491241602720899986108455874184431680527 * (3628765471915844288118784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))) = N3.frac (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625) (4869649120211355613540517990571832527513809519441947409089937676721230565208578205298757875762834465939615350400289937299623178753820614053256497563027690749952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4869649120211355613540517990571832527513809519441947409089937676721230565208578205298757875762834465939615350400289937299623178753820614053256497563027690749952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * (2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 : Int) = (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 1 * 4869649120211355613540517990571832527513809519441947409089937676721230565208578205298757875762834465939615350400289937299623178753820614053256497563027690749952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2)))) = N3.frac (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625) (2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G031082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G031082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51567858917 : Int) * 1099511627776 - (825085742671 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825085742671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825085742671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825085742671 : Int) = (1 : Int) * 1099511627776 * (825085742671 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) / q11EdgeS001G031082F02LogDown) = N3.frac (1) (825085742671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29669773240968468559529312292504149714606263543447786336761448518568268714168013626731674638736905388566373861019170094916034633746257080 : Int) * 2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 - (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531) * (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) = (-53832324352054448479757918958228440158863886014324064717971189427555575702588530736570390897081431049255162968846777870631089748786584475701254016501951331823485 : Int) * 103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 * 2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) = N3.frac (-53832324352054448479757918958228440158863886014324064717971189427555575702588530736570390897081431049255162968846777870631089748786584475701254016501951331823485) (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53832324352054448479757918958228440158863886014324064717971189427555575702588530736570390897081431049255162968846777870631089748786584475701254016501951331823485 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) * (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Int) = (56832219177356626769357090344624789562125440650722116454698326387952607022189440168464095316098792730350718302663173015638895077248152577898529322678354527185588162722450811667 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogK : Rat) * L2.lo)) = N3.frac (56832219177356626769357090344624789562125440650722116454698326387952607022189440168464095316098792730350718302663173015638895077248152577898529322678354527185588162722450811667) (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29669773240968468559529312292504149714606263543447786336761448518568268714168013626731674638736905388566373861019170094916034633746257080 : Int) * 2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 + (50064047392378231130092613689070246481083795654076436074507770405142353188635747401401812427840757817841427614238307998428900159272957837476806640625 : Int) * 103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531) * (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) = (-53832324344344585181331671364194177650747068056237160187243418272081379060196608345520485797265551935367686264899198018038390317028533851173218509530523109167235 : Int) * 103330729185512447831302509723220082658600209661303878766845348932242040997600418249604412937153448225120659184649466191154215127295858531 * 2434824560105677806770258995285916263756904759720973704544968838360615282604289102649378937881417232969807675200144968649811589376910307026628248781513845374976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) = N3.frac (-53832324344344585181331671364194177650747068056237160187243418272081379060196608345520485797265551935367686264899198018038390317028533851173218509530523109167235) (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825085742671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53832324344344585181331671364194177650747068056237160187243418272081379060196608345520485797265551935367686264899198018038390317028533851173218509530523109167235 : Int) * 825085742671 + (1 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) * (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) = (-53832324344117358504839583719810766243722964495620658614822788053318345673826720045467501471706270005894481342807410509890150197980922951479505004605396656853123 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 * 825085742671 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) / q11EdgeS001G031082F02LogDown)) = N3.frac (-53832324344117358504839583719810766243722964495620658614822788053318345673826720045467501471706270005894481342807410509890150197980922951479505004605396656853123) (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53832324344117358504839583719810766243722964495620658614822788053318345673826720045467501471706270005894481342807410509890150197980922951479505004605396656853123 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152) * (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Int) = (56832219178113566655055002817736739470453255824051325197287781964537404395485379012560443726626767082985214277883253676977159113975840159642907076299137869849888497250504365293 : Int) * 187481491128137191121309942637015552309281666498514975249962600553767376760530260904002178216869126938675190990411162586035492382022093641050375156176566093873152 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) / q11EdgeS001G031082F02LogDown)) + ((q11EdgeS001G031082F02LogK : Rat) * L2.hi)) = N3.frac (56832219178113566655055002817736739470453255824051325197287781964537404395485379012560443726626767082985214277883253676977159113975840159642907076299137869849888497250504365293) (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494909670806 : Int) * 17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 ≤ (56832219177356626769357090344624789562125440650722116454698326387952607022189440168464095316098792730350718302663173015638895077248152577898529322678354527185588162722450811667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17651756156569078856481256761674552955497643185928273979993751343683482813749640673484691512622117276348234545426455608277157760000346242115420882924043831719055636075582062592 rfl
  have hInt115 : (56832219177356626769357090344624789562125440650722116454698326387952607022189440168464095316098792730350718302663173015638895077248152577898529322678354527185588162722450811667 : Int) * 1099511627776 < ((3494909670806 : Int)+1) * 17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227872132475987130276969884464167777122755001567432125234920736715780259268458243904432233951247643187897407852196829508514654972158720905893276104635643480944363924417937407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogK : Rat) * L2.lo))) = N3.frac (3494909670806) 1099511627776 := root129_rdn_cert (3494909670806 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494909670854 : Int)-1) * 17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 < (56832219178113566655055002817736739470453255824051325197287781964537404395485379012560443726626767082985214277883253676977159113975840159642907076299137869849888497250504365293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9573432423742102595338480376044717967208814064252565338637354372664951024422920193439251472808469741701480531383072608890975708434458399943426325627358038400555120300149178367 rfl
  have hInt119 : (56832219178113566655055002817736739470453255824051325197287781964537404395485379012560443726626767082985214277883253676977159113975840159642907076299137869849888497250504365293 : Int) * 1099511627776 ≤ (3494909670854 : Int) * 17879628289045065986758226646138720732620398187495706105228672080399263073018098917389123746573364919536131953278652437785672414972504963021314159028679475200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8306195865302963391419746270094002765411584123243140766591317707734312048595178723949872273764895177834651421895579828894696706538046563077887833401321436799444879699850821632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) / q11EdgeS001G031082F02LogDown)) + ((q11EdgeS001G031082F02LogK : Rat) * L2.hi))) = N3.frac (3494909670854) 1099511627776 := root129_rup_cert (3494909670854 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082F02LogPositive.lo = N3.frac (1747454835403) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G031082F02LogPositive.hi = N3.frac (1747454835427) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494909670806 : Int) * 549755813888 = (1747454835403 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogK : Rat) * L2.lo))) = q11EdgeS001G031082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494909670854 : Int) * 549755813888 = (1747454835427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082F02LogY * q11EdgeS001G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F02LogY) * q11EdgeS001G031082F02LogP6) / ((1 : Rat) - (q11EdgeS001G031082F02LogY ^ 2))))) + ((q11EdgeS001G031082F02LogUp - q11EdgeS001G031082F02LogDown) / q11EdgeS001G031082F02LogDown)) + ((q11EdgeS001G031082F02LogK : Rat) * L2.hi))) = q11EdgeS001G031082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082F02LogValue : QI := ⟨((1747454835403 : Rat) / 549755813888), ((1747454835427 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F02LogValue_exact : logI q11EdgeS001G031082F02LogArgument = q11EdgeS001G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082F02LogArgument q11EdgeS001G031082F02LogK q11EdgeS001G031082F02LogPositive q11EdgeS001G031082F02LogValue q11EdgeS001G031082F02LogK_exact q11EdgeS001G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02LogArgument = N3.frac (966323931163391378429877617868626945342281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (966323931163391378429877617868626945342281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966323931163391378429877617868626945342280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F02LogPositive.lo = N3.frac (1747454835403) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G031082F02LogPositive.hi = N3.frac (1747454835427) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082F02LogValue.lo = N3.frac (1747454835403) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G031082F02LogValue.hi = N3.frac (1747454835427) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747454835403 : Int) * 549755813888 = (1747454835403 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G031082F02LogPositive.lo = q11EdgeS001G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747454835427 : Int) * 549755813888 = (1747454835427 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082F02LogPositive.hi = q11EdgeS001G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082F02AtanMagnitude : Rat := ((982696198661767162909 : Rat) / 25141843590000000000)
def q11EdgeS001G031082F02AtanReduced : Rat := ((25141843590000000000 : Rat) / 982696198661767162909)
def q11EdgeS001G031082F02AtanRatio : Rat := ((25141843590000000000 : Rat) / 982696198661767162909)
def q11EdgeS001G031082F02AtanDown : Rat := ((3516314275 : Rat) / 137438953472)
def q11EdgeS001G031082F02AtanUp : Rat := ((28130514201 : Rat) / 1099511627776)
def q11EdgeS001G031082F02AtanIndex : Nat := 0
theorem q11EdgeS001G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082F02AtanArgument = q11EdgeS001G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082F02AtanArgument = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (982696198661767162909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982696198661767162909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082F02AtanMagnitude = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982696198661767162909 : Int) * 25141843590000000000 = (982696198661767162909 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082F02AtanArgument = q11EdgeS001G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082F02AtanMagnitude = q11EdgeS001G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G031082F02AtanMagnitude = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (982696198661767162909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957554355071767162908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (982696198661767162909 : Int) = (25141843590000000000 : Int) * 1 * (982696198661767162909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082F02AtanMagnitude) = N3.frac (25141843590000000000) (982696198661767162909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082F02AtanReduced = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hInt14 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 982696198661767162909 = (25141843590000000000 : Int) * 982696198661767162909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082F02AtanMagnitude) = q11EdgeS001G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082F02AtanIndex_exact : atIdx q11EdgeS001G031082F02AtanReduced = q11EdgeS001G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G031082F02AtanReduced = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (982696198661767162909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982696198661767162908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 982696198661767162909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781561449941767162908 rfl
  have hBridge13 : q11EdgeS001G031082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082F02AtanIndex]
theorem q11EdgeS001G031082F02AtanRatio_exact : (q11EdgeS001G031082F02AtanReduced - (q11EdgeS001G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082F02AtanReduced * ((q11EdgeS001G031082F02AtanIndex : Rat) / 4)) = q11EdgeS001G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G031082F02AtanReduced = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 982696198661767162909) * (982696198661767162909 : Int) = (25141843590000000000 : Int) * 982696198661767162909 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082F02AtanReduced - ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (982696198661767162909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 982696198661767162909 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082F02AtanReduced * ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082F02AtanReduced * ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (982696198661767162909 : Int) = (25141843590000000000 : Int) * 982696198661767162909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F02AtanReduced - ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F02AtanReduced * ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (982696198661767162909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082F02AtanRatio = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hInt35 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (982696198661767162909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 982696198661767162909 = (25141843590000000000 : Int) * 982696198661767162909 := rfl
  have hBridge38 : ((q11EdgeS001G031082F02AtanReduced - ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F02AtanReduced * ((q11EdgeS001G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082F02AtanDown_exact : rdn q11EdgeS001G031082F02AtanRatio = q11EdgeS001G031082F02AtanDown := by
  have hBridge1 : q11EdgeS001G031082F02AtanRatio = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hInt2 : 0 < (982696198661767162909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28130514200 : Int) * 982696198661767162909 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189629382534662192200 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((28130514200 : Int)+1) * 982696198661767162909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793066816127104970708 rfl
  have hBridge5 : (rdn q11EdgeS001G031082F02AtanRatio) = N3.frac (28130514200) 1099511627776 := root129_rdn_cert (28130514200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28130514200 : Int) * 137438953472 = (3516314275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082F02AtanRatio) = q11EdgeS001G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082F02AtanUp_exact : rup q11EdgeS001G031082F02AtanRatio = q11EdgeS001G031082F02AtanUp := by
  have hBridge1 : q11EdgeS001G031082F02AtanRatio = N3.frac (25141843590000000000) (982696198661767162909) := rfl
  have hInt2 : 0 < (982696198661767162909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28130514201 : Int)-1) * 982696198661767162909 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189629382534662192199 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (28130514201 : Int) * 982696198661767162909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793066816127104970709 rfl
  have hBridge5 : (rup q11EdgeS001G031082F02AtanRatio) = N3.frac (28130514201) 1099511627776 := root129_rup_cert (28130514201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F02AtanUp = N3.frac (28130514201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28130514201 : Int) * 1099511627776 = (28130514201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082F02AtanRatio) = q11EdgeS001G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082F02AtanH0 : Rat := ((1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G031082F02AtanH1 : Rat := ((29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G031082F02AtanH2 : Rat := ((4668628035783840791467376005033540200792113041188619739521085534804797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G031082F02AtanH3 : Rat := ((35306406047533042249300454444585722970008158319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G031082F02AtanH4 : Rat := ((207672845051539270421999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F02AtanP1 : Rat := ((12364466080568775625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G031082F02AtanP2 : Rat := ((152880021457535780245210105711594140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G031082F02AtanP3 : Rat := ((1890279839708327744982757758913052045616990527080322265625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G031082F02AtanP4 : Rat := ((23372300960856600593617202425794658345855262541669298386448252221832275390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G031082F02AtanP5 : Rat := ((288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G031082F02AtanP6 : Rat := ((3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G031082F02AtanH6_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 6 0 = q11EdgeS001G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082F02AtanH5_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 5 1 = q11EdgeS001G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12364466080568775625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH6)) = q11EdgeS001G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 5 0 q11EdgeS001G031082F02AtanH6 q11EdgeS001G031082F02AtanH5 q11EdgeS001G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1854684cace0922a : q11EdgeS001G031082F02AtanH4 = N3.frac (207672845051539270421999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanH4_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 4 2 = q11EdgeS001G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH4 = N3.frac (207672845051539270421999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1854684cace0922a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12364466080568775625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-12364466080568775625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH5) = N3.frac (-12364466080568775625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-12364466080568775625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207672845051539270421999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH5)) = N3.frac (207672845051539270421999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207672845051539270421999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207672845051539270421999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH5)) = q11EdgeS001G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 4 1 q11EdgeS001G031082F02AtanH5 q11EdgeS001G031082F02AtanH4 q11EdgeS001G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77f2f4fc2c388f84 : q11EdgeS001G031082F02AtanH3 = N3.frac (35306406047533042249300454444585722970008158319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanH3_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 3 3 = q11EdgeS001G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH3 = N3.frac (35306406047533042249300454444585722970008158319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77f2f4fc2c388f84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH4 = N3.frac (207672845051539270421999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1854684cace0922a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12364466080568775625 : Int) * (207672845051539270421999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2567763848494972413160471327040236494974375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH4) = N3.frac (-2567763848494972413160471327040236494974375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2567763848494972413160471327040236494974375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35306406047533042249300454444585722970008158319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH4)) = N3.frac (35306406047533042249300454444585722970008158319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35306406047533042249300454444585722970008158319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35306406047533042249300454444585722970008158319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH4)) = q11EdgeS001G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 3 2 q11EdgeS001G031082F02AtanH4 q11EdgeS001G031082F02AtanH3 q11EdgeS001G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a717ba626381e2e7 : q11EdgeS001G031082F02AtanH2 = N3.frac (4668628035783840791467376005033540200792113041188619739521085534804797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanH2_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 2 4 = q11EdgeS001G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH2 = N3.frac (4668628035783840791467376005033540200792113041188619739521085534804797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a717ba626381e2e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH3 = N3.frac (35306406047533042249300454444585722970008158319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77f2f4fc2c388f84
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12364466080568775625 : Int) * (35306406047533042249300454444585722970008158319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-436544860001510591736871758522162683104446003306888566022988174375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH3) = N3.frac (-436544860001510591736871758522162683104446003306888566022988174375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-436544860001510591736871758522162683104446003306888566022988174375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668628035783840791467376005033540200792113041188619739521085534804797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH3)) = N3.frac (4668628035783840791467376005033540200792113041188619739521085534804797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668628035783840791467376005033540200792113041188619739521085534804797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668628035783840791467376005033540200792113041188619739521085534804797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH3)) = q11EdgeS001G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 2 3 q11EdgeS001G031082F02AtanH3 q11EdgeS001G031082F02AtanH2 q11EdgeS001G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecb2b2198ff8ed98 : q11EdgeS001G031082F02AtanH1 = N3.frac (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanH1_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 1 5 = q11EdgeS001G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH1 = N3.frac (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecb2b2198ff8ed98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH2 = N3.frac (4668628035783840791467376005033540200792113041188619739521085534804797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a717ba626381e2e7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12364466080568775625 : Int) * (4668628035783840791467376005033540200792113041188619739521085534804797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-11545018598248345501432840090382093705876685160594098248279921095021202910704563533334625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH2) = N3.frac (-11545018598248345501432840090382093705876685160594098248279921095021202910704563533334625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-11545018598248345501432840090382093705876685160594098248279921095021202910704563533334625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH2)) = N3.frac (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH2)) = q11EdgeS001G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 1 4 q11EdgeS001G031082F02AtanH2 q11EdgeS001G031082F02AtanH1 q11EdgeS001G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ede11cd2b56d3e0b : q11EdgeS001G031082F02AtanH0 = N3.frac (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanH0_exact : hsum (-q11EdgeS001G031082F02AtanDown ^ 2) 0 6 = q11EdgeS001G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge8 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (-12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F02AtanH0 = N3.frac (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ede11cd2b56d3e0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F02AtanH1 = N3.frac (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecb2b2198ff8ed98
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12364466080568775625 : Int) * (29398161889730894524999251786320015106474698248391360520310997816458858812422469131989464991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-363492575516647303585093831352598762368390527912664979761351684877099838479136724920153130443157520723671644375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH1) = N3.frac (-363492575516647303585093831352598762368390527912664979761351684877099838479136724920153130443157520723671644375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-363492575516647303585093831352598762368390527912664979761351684877099838479136724920153130443157520723671644375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH1)) = N3.frac (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F02AtanDown ^ 2)) * q11EdgeS001G031082F02AtanH1)) = q11EdgeS001G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F02AtanDown ^ 2) 0 5 q11EdgeS001G031082F02AtanH1 q11EdgeS001G031082F02AtanH0 q11EdgeS001G031082F02AtanH1_exact hBridge33
theorem q11EdgeS001G031082F02AtanP0_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69c2f6c5a97b0d73 : q11EdgeS001G031082F02AtanP1 = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP1_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP1 = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69c2f6c5a97b0d73
  have hBridge2 : q11EdgeS001G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP0 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12364466080568775625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (12364466080568775625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP0 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 0 q11EdgeS001G031082F02AtanP0 q11EdgeS001G031082F02AtanP1 q11EdgeS001G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1939b73ca35a437 : q11EdgeS001G031082F02AtanP2 = N3.frac (152880021457535780245210105711594140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP2_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP2 = N3.frac (152880021457535780245210105711594140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f1939b73ca35a437
  have hBridge2 : q11EdgeS001G031082F02AtanP1 = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69c2f6c5a97b0d73
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12364466080568775625 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (152880021457535780245210105711594140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP1 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (152880021457535780245210105711594140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152880021457535780245210105711594140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (152880021457535780245210105711594140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP1 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 1 q11EdgeS001G031082F02AtanP1 q11EdgeS001G031082F02AtanP2 q11EdgeS001G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e61a68f701bca64 : q11EdgeS001G031082F02AtanP3 = N3.frac (1890279839708327744982757758913052045616990527080322265625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP3_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP3 = N3.frac (1890279839708327744982757758913052045616990527080322265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2e61a68f701bca64
  have hBridge2 : q11EdgeS001G031082F02AtanP2 = N3.frac (152880021457535780245210105711594140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f1939b73ca35a437
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152880021457535780245210105711594140625 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1890279839708327744982757758913052045616990527080322265625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP2 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (1890279839708327744982757758913052045616990527080322265625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1890279839708327744982757758913052045616990527080322265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1890279839708327744982757758913052045616990527080322265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP2 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 2 q11EdgeS001G031082F02AtanP2 q11EdgeS001G031082F02AtanP3 q11EdgeS001G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f1e7f4db91b88442 : q11EdgeS001G031082F02AtanP4 = N3.frac (23372300960856600593617202425794658345855262541669298386448252221832275390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP4_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP4 = N3.frac (23372300960856600593617202425794658345855262541669298386448252221832275390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f1e7f4db91b88442
  have hBridge2 : q11EdgeS001G031082F02AtanP3 = N3.frac (1890279839708327744982757758913052045616990527080322265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2e61a68f701bca64
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1890279839708327744982757758913052045616990527080322265625 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (23372300960856600593617202425794658345855262541669298386448252221832275390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP3 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (23372300960856600593617202425794658345855262541669298386448252221832275390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23372300960856600593617202425794658345855262541669298386448252221832275390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (23372300960856600593617202425794658345855262541669298386448252221832275390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP3 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 3 q11EdgeS001G031082F02AtanP3 q11EdgeS001G031082F02AtanP4 q11EdgeS001G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0540e8e6aa695e05 : q11EdgeS001G031082F02AtanP5 = N3.frac (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP5_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP5 = N3.frac (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0540e8e6aa695e05
  have hBridge2 : q11EdgeS001G031082F02AtanP4 = N3.frac (23372300960856600593617202425794658345855262541669298386448252221832275390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f1e7f4db91b88442
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23372300960856600593617202425794658345855262541669298386448252221832275390625 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP4 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP4 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 4 q11EdgeS001G031082F02AtanP4 q11EdgeS001G031082F02AtanP5 q11EdgeS001G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3e70a0c4c57318e0 : q11EdgeS001G031082F02AtanP6 = N3.frac (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanP6_exact : (q11EdgeS001G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G031082F02AtanP6 = N3.frac (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3e70a0c4c57318e0
  have hBridge2 : q11EdgeS001G031082F02AtanP5 = N3.frac (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0540e8e6aa695e05
  have hBridge3 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3516314275 : Int) * (3516314275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12364466080568775625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F02AtanDown ^ 2) = (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanDown) := pow_two q11EdgeS001G031082F02AtanDown
  have hBridge10 : (q11EdgeS001G031082F02AtanDown ^ 2) = N3.frac (12364466080568775625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288986022455356440870587077436241765482999175208289919588315190005193400704231853580474853515625 : Int) * (12364466080568775625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F02AtanP5 * (q11EdgeS001G031082F02AtanDown ^ 2)) = N3.frac (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F02AtanP5 * (q11EdgeS001G031082F02AtanDown ^ 2)) = q11EdgeS001G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F02AtanDown ^ 2) 5 q11EdgeS001G031082F02AtanP5 q11EdgeS001G031082F02AtanP6 q11EdgeS001G031082F02AtanP5_exact hBridge19
def q11EdgeS001G031082F02AtanSeries : QI := ⟨((1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Rat) / (9009 * 2 ^ 481)), ((1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G031082F02AtanShifted : QI := ⟨((1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Rat) / (9009 * 2 ^ 481)), ((1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G031082F02AtanPositive : QI := ⟨((8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G031082F02AtanValue : QI := ⟨((1698984447359 : Rat) / 1099511627776), ((1698984447361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a9e83405d115b7b8 : q11EdgeS001G031082F02AtanSeries.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2980c27044951196 : q11EdgeS001G031082F02AtanSeries.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanSeries_exact : atser q11EdgeS001G031082F02AtanRatio = q11EdgeS001G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082F02AtanRatio q11EdgeS001G031082F02AtanDown q11EdgeS001G031082F02AtanUp q11EdgeS001G031082F02AtanH0 q11EdgeS001G031082F02AtanP6 q11EdgeS001G031082F02AtanSeries
    q11EdgeS001G031082F02AtanDown_exact q11EdgeS001G031082F02AtanUp_exact q11EdgeS001G031082F02AtanH0_exact q11EdgeS001G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02AtanDown = N3.frac (3516314275) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G031082F02AtanUp = N3.frac (28130514201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082F02AtanH0 = N3.frac (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ede11cd2b56d3e0b
  have hBridge7 : q11EdgeS001G031082F02AtanP6 = N3.frac (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3e70a0c4c57318e0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3516314275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3516314275 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3516314275 : Int) * (1666237477523444173870082801029458214648291968018996181509994955025467455071650682227111494491337026749234409244457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (5859014627755678395744954148691868615683803151513039744214086315534034200816366441728680940096472250994389798547476113723675 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) = N3.frac (5859014627755678395744954148691868615683803151513039744214086315534034200816366441728680940096472250994389798547476113723675) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3516314275 : Int) * (3573157872407741232992208982900688381079579926344573928309230335363012541739520495782732789252057135105133056640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) = N3.frac (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat)) = N3.frac (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5859014627755678395744954148691868615683803151513039744214086315534034200816366441728680940096472250994389798547476113723675 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) - ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat))) = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5859014627755678395744954148691868615683803151513039744214086315534034200816366441728680940096472250994389798547476113723675 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (12564346033575969118076605410356921461716766806008873872906573242499998307522709250975900605357575077285782992839813232421875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1438757543639332101609191237436496718027928341964399591042418258263224913902312474932763129062784275672678908813817154528519802443503599640879904975 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) + ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat))) = N3.frac (1438757543639332101609191237436496718027928341964399591042418258263224913902312474932763129062784275672678908813817154528519802443503599640879904975) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28130514201 : Int) * 137438953472 - (3516314275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G031082F02AtanUp - q11EdgeS001G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1438757543639332101609191237436496718027928341964399591042418258263224913902312474932763129062784275672678908813817154528519802443503599640879904975 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) + ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F02AtanUp - q11EdgeS001G031082F02AtanDown)) = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082F02AtanSeries.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a9e83405d115b7b8
  have hBridge52 : q11EdgeS001G031082F02AtanSeries.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2980c27044951196
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) - ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat))) = q11EdgeS001G031082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanH0) + ((q11EdgeS001G031082F02AtanDown * q11EdgeS001G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F02AtanUp - q11EdgeS001G031082F02AtanDown)) = q11EdgeS001G031082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d3ba17b290eaaa0 : q11EdgeS001G031082F02AtanShifted.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f46b6400ecc10dc : q11EdgeS001G031082F02AtanShifted.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanShifted_exact : atanS q11EdgeS001G031082F02AtanReduced = q11EdgeS001G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082F02AtanReduced q11EdgeS001G031082F02AtanRatio q11EdgeS001G031082F02AtanIndex q11EdgeS001G031082F02AtanSeries q11EdgeS001G031082F02AtanShifted
    q11EdgeS001G031082F02AtanIndex_exact q11EdgeS001G031082F02AtanRatio_exact q11EdgeS001G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02AtanSeries.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a9e83405d115b7b8
  have hBridge5 : q11EdgeS001G031082F02AtanSeries.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2980c27044951196
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082F02AtanSeries.lo) = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082F02AtanSeries.hi) = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082F02AtanShifted.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d3ba17b290eaaa0
  have hBridge17 : q11EdgeS001G031082F02AtanShifted.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f46b6400ecc10dc
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082F02AtanSeries.lo) = q11EdgeS001G031082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082F02AtanSeries.hi) = q11EdgeS001G031082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_831ff89e77b246b1 : q11EdgeS001G031082F02AtanPositive.lo = N3.frac (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61a6cbfb6ce29d2b : q11EdgeS001G031082F02AtanPositive.hi = N3.frac (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F02AtanPositive_exact : atanP q11EdgeS001G031082F02AtanMagnitude = q11EdgeS001G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082F02AtanMagnitude q11EdgeS001G031082F02AtanReduced q11EdgeS001G031082F02AtanShifted q11EdgeS001G031082F02AtanPositive
    q11EdgeS001G031082F02AtanReduced_exact q11EdgeS001G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02AtanMagnitude = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (982696198661767162909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957554355071767162908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082F02AtanShifted.lo = N3.frac (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d3ba17b290eaaa0
  have hBridge24 : q11EdgeS001G031082F02AtanShifted.hi = N3.frac (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f46b6400ecc10dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1438757543690489055259028131787737797600295786104961739623918636427880735811831063578181893838140956734243721018011760443760833670091202969568884943 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F02AtanShifted.hi) = N3.frac (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1438757543639332101591777053833960424830274166865644897896478819470096614714463964418658131408557800650826310574791555471401707215427618500743186225 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F02AtanShifted.lo) = N3.frac (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082F02AtanPositive.lo = N3.frac (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_831ff89e77b246b1
  have hBridge46 : q11EdgeS001G031082F02AtanPositive.hi = N3.frac (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61a6cbfb6ce29d2b
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F02AtanShifted.hi) = q11EdgeS001G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F02AtanShifted.lo) = q11EdgeS001G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082F02AtanValue_exact : atanI q11EdgeS001G031082F02AtanArgument = q11EdgeS001G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082F02AtanArgument q11EdgeS001G031082F02AtanMagnitude q11EdgeS001G031082F02AtanPositive q11EdgeS001G031082F02AtanValue
    q11EdgeS001G031082F02AtanMagnitude_exact q11EdgeS001G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02AtanArgument = N3.frac (982696198661767162909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (982696198661767162909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982696198661767162909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F02AtanPositive.lo = N3.frac (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_831ff89e77b246b1
  have hBridge10 : q11EdgeS001G031082F02AtanPositive.hi = N3.frac (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61a6cbfb6ce29d2b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698984447359 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2665129522534074029919148039284581146216852463198204051061630078242455850477085807567664588869017601517972843468882211575676298755832882129369657393967892858404864 rfl
  have hInt13 : (8288847792183259068068271865662985408458662596014338293613331115791831247980024276431492410964558704481363834927945361225451042802203922145362996599621383991137889 : Int) * 1099511627776 < ((1698984447359 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2699065860499063103205548586082895364496557087901330002376584233217080510268776861740776131212120850664583465749095744369355976042504703763187142606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G031082F02AtanPositive.lo) = N3.frac (1698984447359) 1099511627776 := root129_rdn_cert (1698984447359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698984447361 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2665129553850059514976799763835749555771873337537591541057930711617171761738971381405195681063808868390494050932886731068364978477871146351251163411404597911093247 rfl
  have hInt17 : (8288847792188137775376897030157666300725431024213284597382665052829344158067444601677556931073721592130905288028932814367059084058096781330150423247470188619819423 : Int) * 1099511627776 ≤ (1698984447361 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2699065829183077618147896861531726954941536213561942512380283599842364599006891287903245039017329583792062258285091224876667296320466439541305636588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G031082F02AtanPositive.hi) = N3.frac (1698984447361) 1099511627776 := root129_rup_cert (1698984447361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082F02AtanValue.lo = N3.frac (1698984447359) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082F02AtanValue.hi = N3.frac (1698984447361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698984447359 : Int) * 1099511627776 = (1698984447359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082F02AtanPositive.lo) = q11EdgeS001G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698984447361 : Int) * 1099511627776 = (1698984447361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082F02AtanPositive.hi) = q11EdgeS001G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082F02 : EV := ⟨⟨((423378502325 : Rat) / 137438953472), ((3387028018719 : Rat) / 1099511627776)⟩, ⟨((1747454835403 : Rat) / 1099511627776), ((1747454835427 : Rat) / 1099511627776)⟩, ⟨((1698984447359 : Rat) / 1099511627776), ((1698984447361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082F02AtU_exact : edge q11EdgeS001G031082F02U q11EdgeS001G031082Y = q11EdgeS001G031082F02 := by
  refine q11Edge082_exact q11EdgeS001G031082F02U q11EdgeS001G031082Y q11EdgeS001G031082F02LogArgument q11EdgeS001G031082F02AtanArgument q11EdgeS001G031082F02LogValue q11EdgeS001G031082F02AtanValue q11EdgeS001G031082F02
    q11EdgeS001G031082F02LogArgument_exact q11EdgeS001G031082F02AtanArgument_exact q11EdgeS001G031082F02LogValue_exact q11EdgeS001G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F02U = N3.frac (982696198661767162909) (200602689021094205000) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (200602689021094205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200602689021094204999 rfl
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (982696198661767162909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982696198661767162909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082F02LogValue.lo = N3.frac (1747454835403) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G031082F02LogValue.hi = N3.frac (1747454835427) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747454835403 : Int) * (1099511627776 : Int) = (1747454835403 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) = N3.frac (1747454835403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747454835427 : Int) * (1099511627776 : Int) = (1747454835427 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) = N3.frac (1747454835427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082F02AtanValue.lo = N3.frac (1698984447359) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082F02AtanValue.hi = N3.frac (1698984447361) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747454835403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647943207627 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (647943207627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (982696198661767162909 : Int) * (647943207627 : Int) * (220564989141826013340190638080000 : Int) = (636731327083765040383476920306943 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (636731327083765040383476920306943) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1698984447359 : Int) * (344632795534103145844047872 : Int) = (66743126933347760279390625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.lo) = N3.frac (66743126933347760279390625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((636731327083765040383476920306943 : Int) * 344632795534103145844047872 + (66743126933347760279390625 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (679446928321107606962286920306943 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.lo)) = N3.frac (679446928321107606962286920306943) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747454835427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647943207651 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (647943207651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (982696198661767162909 : Int) * (647943207651 : Int) * (220564989141826013340190638080000 : Int) = (636731327107349749151359332216759 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (636731327107349749151359332216759) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1698984447361 : Int) * (344632795534103145844047872 : Int) = (66743126933426328540609375 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.hi) = N3.frac (66743126933426328540609375) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((636731327107349749151359332216759 : Int) * 344632795534103145844047872 + (66743126933426328540609375 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (679446928344742599417349332216759 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.hi)) = N3.frac (679446928344742599417349332216759) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3387028018600 : Int) * 220564989141826013340190638080000 ≤ (679446928321107606962286920306943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174743400797057747868779196448768 rfl
  have hInt80 : (679446928321107606962286920306943 : Int) * 1099511627776 < ((3387028018600 : Int)+1) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45821588344768265471411441631231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.lo))) = N3.frac (3387028018600) 1099511627776 := root129_rdn_cert (3387028018600 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3387028018719 : Int)-1) * 220564989141826013340190638080000 < (679446928344742599417349332216759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135023708800739224360682975657983 rfl
  have hInt84 : (679446928344742599417349332216759 : Int) * 1099511627776 ≤ (3387028018719 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85541280341086788979507662422016 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.hi))) = N3.frac (3387028018719) 1099511627776 := root129_rup_cert (3387028018719 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082F02.g.lo = N3.frac (423378502325) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3387028018600 : Int) * 137438953472 = (423378502325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.lo))) = q11EdgeS001G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082F02.g.hi = N3.frac (3387028018719) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3387028018719 : Int) * 1099511627776 = (3387028018719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F02AtanValue.hi))) = q11EdgeS001G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082F02.l.lo = N3.frac (1747454835403) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747454835403 : Int) * 1099511627776 = (1747454835403 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.lo) = q11EdgeS001G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082F02.l.hi = N3.frac (1747454835427) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747454835427 : Int) * 1099511627776 = (1747454835427 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F02LogValue.hi) = q11EdgeS001G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082F02.a.lo = N3.frac (1698984447359) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698984447359 : Int) * 1099511627776 = (1698984447359 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082F02AtanValue.lo = q11EdgeS001G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082F02.a.hi = N3.frac (1698984447361) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698984447361 : Int) * 1099511627776 = (1698984447361 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082F02AtanValue.hi = q11EdgeS001G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082F02_exact : edge (q11EdgeS001G031082X + frequencyEdge 2) q11EdgeS001G031082Y = q11EdgeS001G031082F02 := by
  rw [q11EdgeS001G031082F02U_exact]
  exact q11EdgeS001G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
