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
def q11EdgeS001G031082P08U : Rat := ((230436114832663894159 : Rat) / 200602689021094205000)
def q11EdgeS001G031082P08LogArgument : Rat := ((53732915318276684857643676888030354317281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082P08AtanArgument : Rat := ((230436114832663894159 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082P08U_exact : q11EdgeS001G031082X - pinnedEdge 8 = q11EdgeS001G031082P08U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (40 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (230436114832663894159 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 8) = N3.frac (230436114832663894159) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P08U = N3.frac (230436114832663894159) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230436114832663894159 : Int) * 200602689021094205000 = (230436114832663894159 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 8) = q11EdgeS001G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P08LogArgument_exact : q11EdgeS001G031082P08U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P08LogArgument := by
  have hBridge1 : q11EdgeS001G031082P08U = N3.frac (230436114832663894159) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230436114832663894159 : Int) * (230436114832663894159 : Int) * (40241438842493829491079455484582025000000 : Int) = (53100803019172660769543676888030354317281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082P08U * q11EdgeS001G031082P08U) = N3.frac (53100803019172660769543676888030354317281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08U ^ 2) = (q11EdgeS001G031082P08U * q11EdgeS001G031082P08U) := pow_two q11EdgeS001G031082P08U
  have hBridge8 : (q11EdgeS001G031082P08U ^ 2) = N3.frac (53100803019172660769543676888030354317281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53100803019172660769543676888030354317281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P08U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P08LogArgument = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 = (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P08U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P08AtanArgument_exact : q11EdgeS001G031082P08U / q11EdgeS001G031082Y = q11EdgeS001G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P08U = N3.frac (230436114832663894159) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230436114832663894159 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (230436114832663894159 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P08U / q11EdgeS001G031082Y) = N3.frac (230436114832663894159) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P08AtanArgument = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230436114832663894159 : Int) * 25141843590000000000 = (230436114832663894159 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P08U / q11EdgeS001G031082Y) = q11EdgeS001G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P08LogK : Int := 1
def q11EdgeS001G031082P08LogDown : Rat := ((367034373559 : Rat) / 549755813888)
def q11EdgeS001G031082P08LogUp : Rat := ((734068747119 : Rat) / 1099511627776)
def q11EdgeS001G031082P08LogY : Rat := ((-182721440329 : Rat) / 916790187447)
theorem q11EdgeS001G031082P08LogK_exact : logRed q11EdgeS001G031082P08LogArgument = q11EdgeS001G031082P08LogK := by
  have hBridge1 : q11EdgeS001G031082P08LogArgument = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17702317315097135415722961657888666689121 : Int) * 53732915318276684857643676888030354317281 + (-23637254148699574229725635349315018046585 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P08LogArgument.num = (53732915318276684857643676888030354317281 : Int) ∧ q11EdgeS001G031082P08LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (17702317315097135415722961657888666689121) (-23637254148699574229725635349315018046585) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53732915318276684857643676888030354317281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53732915318276684857643676888030354317281 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53732915318276684857643676888030354317281 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53732915318276684857643676888030354317281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P08LogArgument / pow2z (1 : Int)) = N3.frac (53732915318276684857643676888030354317281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80482877684987658982158910969164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80482877684987658982158910969164049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53732915318276684857643676888030354317281 : Int) * 3 ≤ (4 : Int) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160732764785120581355704613212565137048157 rfl
  have hBridge42 : (q11EdgeS001G031082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80482877684987658982158910969164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80482877684987658982158910969164049999999 rfl
  have hInt45 : (2 : Int) * 80482877684987658982158910969164050000000 ≤ (53732915318276684857643676888030354317281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232990584854736608613208725762962951843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53732915318276684857643676888030354317281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G031082P08LogDown_exact : rdn (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK) = q11EdgeS001G031082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogArgument = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53732915318276684857643676888030354317281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK) = N3.frac (53732915318276684857643676888030354317281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80482877684987658982158910969164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734068747118 : Int) * 80482877684987658982158910969164050000000 ≤ (53732915318276684857643676888030354317281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78231784651539121038483650584953576397056 rfl
  have hInt18 : (53732915318276684857643676888030354317281 : Int) * 1099511627776 < ((734068747118 : Int)+1) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2251093033448537943675260384210473602943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK)) = N3.frac (734068747118) 1099511627776 := root129_rdn_cert (734068747118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P08LogDown = N3.frac (367034373559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734068747118 : Int) * 549755813888 = (367034373559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK)) = q11EdgeS001G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P08LogUp_exact : rup (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK) = q11EdgeS001G031082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogArgument = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53732915318276684857643676888030354317281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (53732915318276684857643676888030354317281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK) = N3.frac (53732915318276684857643676888030354317281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80482877684987658982158910969164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734068747119 : Int)-1) * 80482877684987658982158910969164050000000 < (53732915318276684857643676888030354317281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78231784651539121038483650584953576397055 rfl
  have hInt18 : (53732915318276684857643676888030354317281 : Int) * 1099511627776 ≤ (734068747119 : Int) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2251093033448537943675260384210473602944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK)) = N3.frac (734068747119) 1099511627776 := root129_rup_cert (734068747119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P08LogUp = N3.frac (734068747119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734068747119 : Int) * 1099511627776 = (734068747119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P08LogArgument / pow2z q11EdgeS001G031082P08LogK)) = q11EdgeS001G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P08LogY_exact : logCoordinate q11EdgeS001G031082P08LogDown = q11EdgeS001G031082P08LogY := by
  have hBridge1 : q11EdgeS001G031082P08LogDown = N3.frac (367034373559) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367034373559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182721440329 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P08LogDown - (1 : Rat)) = N3.frac (-182721440329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367034373559 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916790187447 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P08LogDown + (1 : Rat)) = N3.frac (916790187447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182721440329 : Int) * 549755813888 * (916790187447 : Int) = (-182721440329 : Int) * 549755813888 * (916790187447 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P08LogDown - (1 : Rat)) / (q11EdgeS001G031082P08LogDown + (1 : Rat))) = N3.frac (-182721440329) (916790187447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P08LogDown = ((q11EdgeS001G031082P08LogDown - (1 : Rat)) / (q11EdgeS001G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P08LogDown = N3.frac (-182721440329) (916790187447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt23 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182721440329 : Int) * 916790187447 = (-182721440329 : Int) * 916790187447 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P08LogDown = q11EdgeS001G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P08LogH0 : Rat := ((163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308 : Rat) / 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865)
def q11EdgeS001G031082P08LogH1 : Rat := ((65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923 : Rat) / 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985)
def q11EdgeS001G031082P08LogH2 : Rat := ((47059071622702312791540373555237349088268515413435715135032716612340199008 : Rat) / 228602232558424112606319151153156213496710054872286970904938264994517159665)
def q11EdgeS001G031082P08LogH3 : Rat := ((8018810369591725050259388094275008917757976657815 : Rat) / 54396449073762177578419546140493155268825008317037)
def q11EdgeS001G031082P08LogH4 : Rat := ((1060670094288144236534452 : Rat) / 9245546725790159360155899)
def q11EdgeS001G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P08LogP1 : Rat := ((33387124755904307628241 : Rat) / 840504247799105396377809)
def q11EdgeS001G031082P08LogP2 : Rat := ((1114700099466318273227778628698404862660754081 : Rat) / 706447390568339968550903196629781237257467640481)
def q11EdgeS001G031082P08LogP3 : Rat := ((37216631286300908911940414675403517518428479622975103018581671601521 : Rat) / 593772032619283409367062730267938216874571571096849275077761727258486129)
def q11EdgeS001G031082P08LogP4 : Rat := ((1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561 : Rat) / 499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361)
def q11EdgeS001G031082P08LogP5 : Rat := ((41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201 : Rat) / 419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049)
def q11EdgeS001G031082P08LogP6 : Rat := ((1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441 : Rat) / 352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641)
theorem q11EdgeS001G031082P08LogH6_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 6 0 = q11EdgeS001G031082P08LogH6 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P08LogH5_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 5 1 = q11EdgeS001G031082P08LogH5 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840504247799105396377809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH6)) = q11EdgeS001G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 5 0 q11EdgeS001G031082P08LogH6 q11EdgeS001G031082P08LogH5 q11EdgeS001G031082P08LogH6_exact hBridge32
theorem q11EdgeS001G031082P08LogH4_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 4 2 = q11EdgeS001G031082P08LogH4 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH4 = N3.frac (1060670094288144236534452) (9245546725790159360155899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (1 : Int) * (9245546725790159360155899 : Int) = (33387124755904307628241 : Int) * 840504247799105396377809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH5) = N3.frac (33387124755904307628241) (9245546725790159360155899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9245546725790159360155899 + (33387124755904307628241 : Int) * 9) * (9245546725790159360155899 : Int) = (1060670094288144236534452 : Int) * 9 * 9245546725790159360155899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH5)) = N3.frac (1060670094288144236534452) (9245546725790159360155899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1060670094288144236534452 : Int) * 9245546725790159360155899 = (1060670094288144236534452 : Int) * 9245546725790159360155899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH5)) = q11EdgeS001G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 4 1 q11EdgeS001G031082P08LogH5 q11EdgeS001G031082P08LogH4 q11EdgeS001G031082P08LogH5_exact hBridge32
theorem q11EdgeS001G031082P08LogH3_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 3 3 = q11EdgeS001G031082P08LogH3 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH3 = N3.frac (8018810369591725050259388094275008917757976657815) (54396449073762177578419546140493155268825008317037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH4 = N3.frac (1060670094288144236534452) (9245546725790159360155899) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9245546725790159360155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7770921296251739654059935162927593609832144045291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (1060670094288144236534452 : Int) * (7770921296251739654059935162927593609832144045291 : Int) = (35412724762855056599921847335345043989404658932 : Int) * 840504247799105396377809 * 9245546725790159360155899 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH4) = N3.frac (35412724762855056599921847335345043989404658932) (7770921296251739654059935162927593609832144045291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7770921296251739654059935162927593609832144045291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54396449073762177578419546140493155268825008317037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7770921296251739654059935162927593609832144045291 + (35412724762855056599921847335345043989404658932 : Int) * 7) * (54396449073762177578419546140493155268825008317037 : Int) = (8018810369591725050259388094275008917757976657815 : Int) * 7 * 7770921296251739654059935162927593609832144045291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH4)) = N3.frac (8018810369591725050259388094275008917757976657815) (54396449073762177578419546140493155268825008317037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54396449073762177578419546140493155268825008317037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54396449073762177578419546140493155268825008317037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8018810369591725050259388094275008917757976657815 : Int) * 54396449073762177578419546140493155268825008317037 = (8018810369591725050259388094275008917757976657815 : Int) * 54396449073762177578419546140493155268825008317037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH4)) = q11EdgeS001G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 3 2 q11EdgeS001G031082P08LogH4 q11EdgeS001G031082P08LogH3 q11EdgeS001G031082P08LogH4_exact hBridge32
theorem q11EdgeS001G031082P08LogH2_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 2 4 = q11EdgeS001G031082P08LogH2 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH2 = N3.frac (47059071622702312791540373555237349088268515413435715135032716612340199008) (228602232558424112606319151153156213496710054872286970904938264994517159665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH3 = N3.frac (8018810369591725050259388094275008917757976657815) (54396449073762177578419546140493155268825008317037) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54396449073762177578419546140493155268825008317037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45720446511684822521263830230631242699342010974457394180987652998903431933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (8018810369591725050259388094275008917757976657815 : Int) * (45720446511684822521263830230631242699342010974457394180987652998903431933 : Int) = (267725022203498054055308664921221277785300887795664190809012722687353415 : Int) * 840504247799105396377809 * 54396449073762177578419546140493155268825008317037 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH3) = N3.frac (267725022203498054055308664921221277785300887795664190809012722687353415) (45720446511684822521263830230631242699342010974457394180987652998903431933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45720446511684822521263830230631242699342010974457394180987652998903431933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228602232558424112606319151153156213496710054872286970904938264994517159665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45720446511684822521263830230631242699342010974457394180987652998903431933 + (267725022203498054055308664921221277785300887795664190809012722687353415 : Int) * 5) * (228602232558424112606319151153156213496710054872286970904938264994517159665 : Int) = (47059071622702312791540373555237349088268515413435715135032716612340199008 : Int) * 5 * 45720446511684822521263830230631242699342010974457394180987652998903431933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH3)) = N3.frac (47059071622702312791540373555237349088268515413435715135032716612340199008) (228602232558424112606319151153156213496710054872286970904938264994517159665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228602232558424112606319151153156213496710054872286970904938264994517159665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228602232558424112606319151153156213496710054872286970904938264994517159665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47059071622702312791540373555237349088268515413435715135032716612340199008 : Int) * 228602232558424112606319151153156213496710054872286970904938264994517159665 = (47059071622702312791540373555237349088268515413435715135032716612340199008 : Int) * 228602232558424112606319151153156213496710054872286970904938264994517159665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH3)) = q11EdgeS001G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 2 3 q11EdgeS001G031082P08LogH3 q11EdgeS001G031082P08LogH2 q11EdgeS001G031082P08LogH3_exact hBridge32
theorem q11EdgeS001G031082P08LogH1_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 1 5 = q11EdgeS001G031082P08LogH1 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH1 = N3.frac (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923) (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH2 = N3.frac (47059071622702312791540373555237349088268515413435715135032716612340199008) (228602232558424112606319151153156213496710054872286970904938264994517159665) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228602232558424112606319151153156213496710054872286970904938264994517159665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (47059071622702312791540373555237349088268515413435715135032716612340199008 : Int) * (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) = (1571167095164198284844540036199715448704238275204850889316857183641646339791267688637546420984928 : Int) * 840504247799105396377809 * 228602232558424112606319151153156213496710054872286970904938264994517159665 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH2) = N3.frac (1571167095164198284844540036199715448704238275204850889316857183641646339791267688637546420984928) (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 + (1571167095164198284844540036199715448704238275204850889316857183641646339791267688637546420984928 : Int) * 3) * (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) = (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923 : Int) * 3 * 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH2)) = N3.frac (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923) (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923 : Int) * 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 = (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923 : Int) * 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH2)) = q11EdgeS001G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 1 4 q11EdgeS001G031082P08LogH2 q11EdgeS001G031082P08LogH1 q11EdgeS001G031082P08LogH2_exact hBridge32
theorem q11EdgeS001G031082P08LogH0_exact : hsum (q11EdgeS001G031082P08LogY ^ 2) 0 6 = q11EdgeS001G031082P08LogH0 := by
  have hBridge1 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt2 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge6 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge8 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P08LogH0 = N3.frac (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308) (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P08LogH1 = N3.frac (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923) (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985) := rfl
  have hInt19 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33387124755904307628241 : Int) * (65618216269069004929600893403716268062947940429182207759065251661167694075601264661040408392942923 : Int) * (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) = (2190803572835316568811981812166384943529294400246726840378410057318713196374642167664006949702980012304643110060215888443 : Int) * 840504247799105396377809 * 192141147521714419934269060102549657842731106461932070609245183432578143207429990917208585915873985 := rfl
  have hBridge23 : ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH1) = N3.frac (2190803572835316568811981812166384943529294400246726840378410057318713196374642167664006949702980012304643110060215888443) (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 + (2190803572835316568811981812166384943529294400246726840378410057318713196374642167664006949702980012304643110060215888443 : Int) * 1) * (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) = (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308 : Int) * 1 * 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH1)) = N3.frac (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308) (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308 : Int) * 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 = (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308 : Int) * 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P08LogY ^ 2) * q11EdgeS001G031082P08LogH1)) = q11EdgeS001G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 0 5 q11EdgeS001G031082P08LogH1 q11EdgeS001G031082P08LogH0 q11EdgeS001G031082P08LogH1_exact hBridge32
theorem q11EdgeS001G031082P08LogP0_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P08LogP0 := by
  have hBridge1 : q11EdgeS001G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P08LogP1_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P08LogP1 := by
  have hBridge1 : q11EdgeS001G031082P08LogP1 = N3.frac (33387124755904307628241) (840504247799105396377809) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33387124755904307628241 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 1 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP0 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33387124755904307628241 : Int) * 840504247799105396377809 = (33387124755904307628241 : Int) * 840504247799105396377809 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP0 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 0 q11EdgeS001G031082P08LogP0 q11EdgeS001G031082P08LogP1 q11EdgeS001G031082P08LogP0_exact hBridge19
theorem q11EdgeS001G031082P08LogP2_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P08LogP2 := by
  have hBridge1 : q11EdgeS001G031082P08LogP2 = N3.frac (1114700099466318273227778628698404862660754081) (706447390568339968550903196629781237257467640481) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP1 = N3.frac (33387124755904307628241) (840504247799105396377809) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706447390568339968550903196629781237257467640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33387124755904307628241 : Int) * (33387124755904307628241 : Int) * (706447390568339968550903196629781237257467640481 : Int) = (1114700099466318273227778628698404862660754081 : Int) * 840504247799105396377809 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP1 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (1114700099466318273227778628698404862660754081) (706447390568339968550903196629781237257467640481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706447390568339968550903196629781237257467640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706447390568339968550903196629781237257467640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114700099466318273227778628698404862660754081 : Int) * 706447390568339968550903196629781237257467640481 = (1114700099466318273227778628698404862660754081 : Int) * 706447390568339968550903196629781237257467640481 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP1 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 1 q11EdgeS001G031082P08LogP1 q11EdgeS001G031082P08LogP2 q11EdgeS001G031082P08LogP1_exact hBridge19
theorem q11EdgeS001G031082P08LogP3_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P08LogP3 := by
  have hBridge1 : q11EdgeS001G031082P08LogP3 = N3.frac (37216631286300908911940414675403517518428479622975103018581671601521) (593772032619283409367062730267938216874571571096849275077761727258486129) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP2 = N3.frac (1114700099466318273227778628698404862660754081) (706447390568339968550903196629781237257467640481) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (706447390568339968550903196629781237257467640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593772032619283409367062730267938216874571571096849275077761727258486129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1114700099466318273227778628698404862660754081 : Int) * (33387124755904307628241 : Int) * (593772032619283409367062730267938216874571571096849275077761727258486129 : Int) = (37216631286300908911940414675403517518428479622975103018581671601521 : Int) * 706447390568339968550903196629781237257467640481 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP2 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (37216631286300908911940414675403517518428479622975103018581671601521) (593772032619283409367062730267938216874571571096849275077761727258486129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593772032619283409367062730267938216874571571096849275077761727258486129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593772032619283409367062730267938216874571571096849275077761727258486129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37216631286300908911940414675403517518428479622975103018581671601521 : Int) * 593772032619283409367062730267938216874571571096849275077761727258486129 = (37216631286300908911940414675403517518428479622975103018581671601521 : Int) * 593772032619283409367062730267938216874571571096849275077761727258486129 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP2 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 2 q11EdgeS001G031082P08LogP2 q11EdgeS001G031082P08LogP3 q11EdgeS001G031082P08LogP2_exact hBridge19
theorem q11EdgeS001G031082P08LogP4_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P08LogP4 := by
  have hBridge1 : q11EdgeS001G031082P08LogP4 = N3.frac (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561) (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP3 = N3.frac (37216631286300908911940414675403517518428479622975103018581671601521) (593772032619283409367062730267938216874571571096849275077761727258486129) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (593772032619283409367062730267938216874571571096849275077761727258486129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37216631286300908911940414675403517518428479622975103018581671601521 : Int) * (33387124755904307628241 : Int) * (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 : Int) = (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561 : Int) * 593772032619283409367062730267938216874571571096849275077761727258486129 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP3 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561) (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561 : Int) * 499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 = (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561 : Int) * 499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP3 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 3 q11EdgeS001G031082P08LogP3 q11EdgeS001G031082P08LogP4 q11EdgeS001G031082P08LogP3_exact hBridge19
theorem q11EdgeS001G031082P08LogP5_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P08LogP5 := by
  have hBridge1 : q11EdgeS001G031082P08LogP5 = N3.frac (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201) (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP4 = N3.frac (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561) (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1242556311750219851882480505866529485673827845523963881157803566219348505950079599558154561 : Int) * (33387124755904307628241 : Int) * (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 : Int) = (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201 : Int) * 499067915640816675153945610655973137253847029771252131452584892032670501837480495888853469911361 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP4 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201) (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201 : Int) * 419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 = (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201 : Int) * 419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP4 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 4 q11EdgeS001G031082P08LogP4 q11EdgeS001G031082P08LogP5 q11EdgeS001G031082P08LogP4_exact hBridge19
theorem q11EdgeS001G031082P08LogP6_exact : (q11EdgeS001G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P08LogP6 := by
  have hBridge1 : q11EdgeS001G031082P08LogP6 = N3.frac (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441) (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641) := rfl
  have hBridge2 : q11EdgeS001G031082P08LogP5 = N3.frac (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201) (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049) := rfl
  have hBridge3 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hInt4 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge8 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge10 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge9.trans hBridge8
  have hInt11 : (419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41485382596640915744712724162087489582398154682597043289043100212448054794994958027208472564700851337608806557201 : Int) * (33387124755904307628241 : Int) * (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 : Int) = (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441 : Int) * 419468703036352006562912417665992253168712616437993193255218797272604921449377712356577170359440926780931057417697388049 * 840504247799105396377809 := rfl
  have hBridge15 : (q11EdgeS001G031082P08LogP5 * (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441) (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441 : Int) * 352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 = (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441 : Int) * 352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 := rfl
  have hBridge19 : (q11EdgeS001G031082P08LogP5 * (q11EdgeS001G031082P08LogY ^ 2)) = q11EdgeS001G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08LogY ^ 2) 5 q11EdgeS001G031082P08LogP5 q11EdgeS001G031082P08LogP6 q11EdgeS001G031082P08LogP5_exact hBridge19
def q11EdgeS001G031082P08LogPositive : QI := ⟨((39737515539 : Rat) / 137438953472), ((79475031975 : Rat) / 274877906944)⟩
theorem q11EdgeS001G031082P08LogPositive_exact : logPos q11EdgeS001G031082P08LogArgument q11EdgeS001G031082P08LogK = q11EdgeS001G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P08LogArgument q11EdgeS001G031082P08LogK q11EdgeS001G031082P08LogDown q11EdgeS001G031082P08LogUp q11EdgeS001G031082P08LogY q11EdgeS001G031082P08LogH0 q11EdgeS001G031082P08LogP6 q11EdgeS001G031082P08LogPositive
    q11EdgeS001G031082P08LogDown_exact q11EdgeS001G031082P08LogUp_exact q11EdgeS001G031082P08LogY_exact q11EdgeS001G031082P08LogH0_exact q11EdgeS001G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08LogDown = N3.frac (367034373559) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P08LogUp = N3.frac (734068747119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P08LogY = N3.frac (-182721440329) (916790187447) := rfl
  have hBridge7 : q11EdgeS001G031082P08LogH0 = N3.frac (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308) (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865) := rfl
  have hBridge8 : q11EdgeS001G031082P08LogP6 = N3.frac (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441) (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367034373559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367034373558 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916790187447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916790187446 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182721440329 : Int) * 1 < (0 : Int) * 916790187447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182721440328 rfl
  have hBridge16 : q11EdgeS001G031082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P08LogY) = N3.frac (182721440329) (916790187447) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182721440329) (916790187447))
  have hInt18 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182721440329 : Int) * (163686254241830839095533262613573402413483651728874106243637647007271607954385061424946217538087736822963100215873710287308 : Int) * (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) = (-29908988137126216801506481375080739034556857654394487690350042653537144541933051755047309999919951688663708153063615172862182168044332 : Int) * 916790187447 * 161495450668995522526721280801407017469954357328627379403259236949952894758010419257282210588384756810658457105813494398865 := rfl
  have hBridge22 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0) = N3.frac (-29908988137126216801506481375080739034556857654394487690350042653537144541933051755047309999919951688663708153063615172862182168044332) (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29908988137126216801506481375080739034556857654394487690350042653537144541933051755047309999919951688663708153063615172862182168044332 : Int) * (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) = (-59817976274252433603012962750161478069113715308788975380700085307074289083866103510094619999839903377327416306127230345724364336088664 : Int) * 1 * 148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) = N3.frac (-59817976274252433603012962750161478069113715308788975380700085307074289083866103510094619999839903377327416306127230345724364336088664) (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323228340292688703853424806860225923396983750095149746568661036976182253413419227822876017314724392223194137863690765281813123555944856194631850656833741527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182721440329 : Int) * (1385077644300471645848806257726157333735201434225451182487371891740003981173117196906473855881800371034498793202718382832772005009513441 : Int) * (323228340292688703853424806860225923396983750095149746568661036976182253413419227822876017314724392223194137863690765281813123555944856194631850656833741527 : Int) = (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 916790187447 * 352565226720835361111049283562616157937229674445902508434399959067194369643032997027966953624497252557355160663988442608636134659984644885404641 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) = N3.frac (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089) (323228340292688703853424806860225923396983750095149746568661036976182253413419227822876017314724392223194137863690765281813123555944856194631850656833741527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916790187447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182721440329 : Int) * (-182721440329 : Int) * (840504247799105396377809 : Int) = (33387124755904307628241 : Int) * 916790187447 * 916790187447 := rfl
  have hBridge37 : (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) = N3.frac (33387124755904307628241) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P08LogY ^ 2) = (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogY) := pow_two q11EdgeS001G031082P08LogY
  have hBridge39 : (q11EdgeS001G031082P08LogY ^ 2) = N3.frac (33387124755904307628241) (840504247799105396377809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840504247799105396377809 - (33387124755904307628241 : Int) * 1) * (840504247799105396377809 : Int) = (807117123043201088749568 : Int) * 1 * 840504247799105396377809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2)) = N3.frac (807117123043201088749568) (840504247799105396377809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (323228340292688703853424806860225923396983750095149746568661036976182253413419227822876017314724392223194137863690765281813123555944856194631850656833741527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840504247799105396377809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310388827642688060872441460569256669740036409863905319540175891390223362150437215650702366329661187131599716145731095542803741268314039687516964774849019904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807117123043201088749568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 840504247799105396377809 * (310388827642688060872441460569256669740036409863905319540175891390223362150437215650702366329661187131599716145731095542803741268314039687516964774849019904 : Int) = (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 323228340292688703853424806860225923396983750095149746568661036976182253413419227822876017314724392223194137863690765281813123555944856194631850656833741527 * (807117123043201088749568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))) = N3.frac (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089) (310388827642688060872441460569256669740036409863905319540175891390223362150437215650702366329661187131599716145731095542803741268314039687516964774849019904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (310388827642688060872441460569256669740036409863905319540175891390223362150437215650702366329661187131599716145731095542803741268314039687516964774849019904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * (155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 : Int) = (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 1 * 310388827642688060872441460569256669740036409863905319540175891390223362150437215650702366329661187131599716145731095542803741268314039687516964774849019904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2)))) = N3.frac (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089) (155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G031082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G031082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G031082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734068747119 : Int) * 549755813888 - (367034373559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734068747118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367034373559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734068747118 : Int) = (1 : Int) * 1099511627776 * (367034373559 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) / q11EdgeS001G031082P08LogDown) = N3.frac (1) (734068747118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59817976274252433603012962750161478069113715308788975380700085307074289083866103510094619999839903377327416306127230345724364336088664 : Int) * 155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 - (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655) * (8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360 : Int) = (-3448579507972520652178419779154496752193432282810765180552715642591867877175974206475923160099500141200395230503156506914397299633961609002913909066682893263 : Int) * 148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 * 155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) = N3.frac (-3448579507972520652178419779154496752193432282810765180552715642591867877175974206475923160099500141200395230503156506914397299633961609002913909066682893263) (8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3448579507972520652178419779154496752193432282810765180552715642591867877175974206475923160099500141200395230503156506914397299633961609002913909066682893263 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360) * (814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000 : Int) = (235358415877148684441961752444414596173164964500216960259174576307450529327243328582545231347383731479398545711293629073051058475289771841729650913692250169615970612919137 : Int) * 8535692760173921673992140165654558417851001271257396287354837013231142459137023430394315074065682646118992194007605127427102884878636091406716531308348047360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogK : Rat) * L2.lo)) = N3.frac (235358415877148684441961752444414596173164964500216960259174576307450529327243328582545231347383731479398545711293629073051058475289771841729650913692250169615970612919137) (814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59817976274252433603012962750161478069113715308788975380700085307074289083866103510094619999839903377327416306127230345724364336088664 : Int) * 155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 + (253083382134080516783519073176991852478562347550620996573968812912602985428146173313470006051304932173070231242613017789369727899007499287004962089 : Int) * 148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655) * (2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120 : Int) = (-1149526493377782872476520977655799567574776170056302316661468673151766152263215269793281365205933158518950897155143690075655114267763846704029662498712354491 : Int) * 148057444490666146648476514092245861927620658945846713342330422846081502943016635975662816365103789357401076777534562643357527934047655 * 155194413821344030436220730284628334870018204931952659770087945695111681075218607825351183164830593565799858072865547771401870634157019843758482387424509952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) = N3.frac (-1149526493377782872476520977655799567574776170056302316661468673151766152263215269793281365205933158518950897155143690075655114267763846704029662498712354491) (2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734068747118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1149526493377782872476520977655799567574776170056302316661468673151766152263215269793281365205933158518950897155143690075655114267763846704029662498712354491 : Int) * 734068747118 + (1 : Int) * 2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120) * (406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160 : Int) = (-164218070481986699871488414841508632310409958135024010081528879647457731341177890745965226471618176845761312386246575170805961291312868315226318698722834093 : Int) * 2845230920057973891330713388551519472617000423752465429118279004410380819712341143464771691355227548706330731335868375809034294959545363802238843769449349120 * 734068747118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) / q11EdgeS001G031082P08LogDown)) = N3.frac (-164218070481986699871488414841508632310409958135024010081528879647457731341177890745965226471618176845761312386246575170805961291312868315226318698722834093) (406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-164218070481986699871488414841508632310409958135024010081528879647457731341177890745965226471618176845761312386246575170805961291312868315226318698722834093 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160) * (38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000 : Int) = (11207543739676568822678355378444009468975710007343794143611828833662329981200029023223123240279233510458901178921737648022183788972824902751211546230950412477579918568163 : Int) * 406461560008281984475816198364502781802428631964637918445468429201482974244620163352110241622175364100904390190838339401290613565649337686034120538492764160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) / q11EdgeS001G031082P08LogDown)) + ((q11EdgeS001G031082P08LogK : Rat) * L2.hi)) = N3.frac (11207543739676568822678355378444009468975710007343794143611828833662329981200029023223123240279233510458901178921737648022183788972824902751211546230950412477579918568163) (38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317900124312 : Int) * 814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000 ≤ (235358415877148684441961752444414596173164964500216960259174576307450529327243328582545231347383731479398545711293629073051058475289771841729650913692250169615970612919137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127289924031030080243730744973818480494924520935821510384560500025724104681225316226900237373034491375813705413817668034100215713567574716285800263435945416900737931149312 rfl
  have hInt115 : (235358415877148684441961752444414596173164964500216960259174576307450529327243328582545231347383731479398545711293629073051058475289771841729650913692250169615970612919137 : Int) * 1099511627776 < ((317900124312 : Int)+1) * 814027095811264197730268494191604463372326018453349713073238087962259527124121039428168780714576973544978351021538269751272476661552056446715977793536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686737171780234117486537749217785982877401497517528202688677587936535422442895723201268543341542482169164645607720601717172260947984481730430177530100054583099262068850687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogK : Rat) * L2.lo))) = N3.frac (317900124312) 1099511627776 := root129_rdn_cert (317900124312 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317900127900 : Int)-1) * 38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000 < (11207543739676568822678355378444009468975710007343794143611828833662329981200029023223123240279233510458901178921737648022183788972824902751211546230950412477579918568163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27625647545190435420282233400787799511083824753672093870240173648313385269562529841937296157656145559177883903831937690517069745514611805283012537578517370010427340095487 rfl
  have hInt119 : (11207543739676568822678355378444009468975710007343794143611828833662329981200029023223123240279233510458901178921737648022183788972824902751211546230950412477579918568163 : Int) * 1099511627776 ≤ (317900127900 : Int) * 38763195038631628463346118771028783970110762783492843479678004188679025101148620925150894319741760644998969096263727131012975079121526497462665609216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11137547493441193043063885370240984459026938029820749609437830540365639831586091083213598162085615085821085192431789440495905333606914692179653071637482629989572659904512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) / q11EdgeS001G031082P08LogDown)) + ((q11EdgeS001G031082P08LogK : Rat) * L2.hi))) = N3.frac (317900127900) 1099511627776 := root129_rup_cert (317900127900 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P08LogPositive.lo = N3.frac (39737515539) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G031082P08LogPositive.hi = N3.frac (79475031975) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317900124312 : Int) * 137438953472 = (39737515539 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogK : Rat) * L2.lo))) = q11EdgeS001G031082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317900127900 : Int) * 274877906944 = (79475031975 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P08LogY * q11EdgeS001G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P08LogY) * q11EdgeS001G031082P08LogP6) / ((1 : Rat) - (q11EdgeS001G031082P08LogY ^ 2))))) + ((q11EdgeS001G031082P08LogUp - q11EdgeS001G031082P08LogDown) / q11EdgeS001G031082P08LogDown)) + ((q11EdgeS001G031082P08LogK : Rat) * L2.hi))) = q11EdgeS001G031082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P08LogValue : QI := ⟨((39737515539 : Rat) / 137438953472), ((79475031975 : Rat) / 274877906944)⟩
theorem q11EdgeS001G031082P08LogValue_exact : logI q11EdgeS001G031082P08LogArgument = q11EdgeS001G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P08LogArgument q11EdgeS001G031082P08LogK q11EdgeS001G031082P08LogPositive q11EdgeS001G031082P08LogValue q11EdgeS001G031082P08LogK_exact q11EdgeS001G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08LogArgument = N3.frac (53732915318276684857643676888030354317281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (53732915318276684857643676888030354317281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53732915318276684857643676888030354317280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P08LogPositive.lo = N3.frac (39737515539) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G031082P08LogPositive.hi = N3.frac (79475031975) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G031082P08LogValue.lo = N3.frac (39737515539) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G031082P08LogValue.hi = N3.frac (79475031975) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39737515539 : Int) * 137438953472 = (39737515539 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G031082P08LogPositive.lo = q11EdgeS001G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79475031975 : Int) * 274877906944 = (79475031975 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G031082P08LogPositive.hi = q11EdgeS001G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P08AtanMagnitude : Rat := ((230436114832663894159 : Rat) / 25141843590000000000)
def q11EdgeS001G031082P08AtanReduced : Rat := ((25141843590000000000 : Rat) / 230436114832663894159)
def q11EdgeS001G031082P08AtanRatio : Rat := ((25141843590000000000 : Rat) / 230436114832663894159)
def q11EdgeS001G031082P08AtanDown : Rat := ((119962747119 : Rat) / 1099511627776)
def q11EdgeS001G031082P08AtanUp : Rat := ((7497671695 : Rat) / 68719476736)
def q11EdgeS001G031082P08AtanIndex : Nat := 0
theorem q11EdgeS001G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P08AtanArgument = q11EdgeS001G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P08AtanArgument = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (230436114832663894159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230436114832663894159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P08AtanMagnitude = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230436114832663894159 : Int) * 25141843590000000000 = (230436114832663894159 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P08AtanArgument = q11EdgeS001G031082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P08AtanMagnitude = q11EdgeS001G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P08AtanMagnitude = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (230436114832663894159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205294271242663894158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (230436114832663894159 : Int) = (25141843590000000000 : Int) * 1 * (230436114832663894159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P08AtanMagnitude) = N3.frac (25141843590000000000) (230436114832663894159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P08AtanReduced = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hInt14 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 230436114832663894159 = (25141843590000000000 : Int) * 230436114832663894159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P08AtanMagnitude) = q11EdgeS001G031082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P08AtanIndex_exact : atIdx q11EdgeS001G031082P08AtanReduced = q11EdgeS001G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P08AtanReduced = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (230436114832663894159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230436114832663894158 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 230436114832663894159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29301366112663894158 rfl
  have hBridge13 : q11EdgeS001G031082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P08AtanIndex]
theorem q11EdgeS001G031082P08AtanRatio_exact : (q11EdgeS001G031082P08AtanReduced - (q11EdgeS001G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P08AtanReduced * ((q11EdgeS001G031082P08AtanIndex : Rat) / 4)) = q11EdgeS001G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P08AtanReduced = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 230436114832663894159) * (230436114832663894159 : Int) = (25141843590000000000 : Int) * 230436114832663894159 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P08AtanReduced - ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (230436114832663894159) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230436114832663894159 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P08AtanReduced * ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P08AtanReduced * ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (230436114832663894159 : Int) = (25141843590000000000 : Int) * 230436114832663894159 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P08AtanReduced - ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P08AtanReduced * ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (230436114832663894159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P08AtanRatio = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hInt35 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (230436114832663894159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 230436114832663894159 = (25141843590000000000 : Int) * 230436114832663894159 := rfl
  have hBridge38 : ((q11EdgeS001G031082P08AtanReduced - ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P08AtanReduced * ((q11EdgeS001G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P08AtanDown_exact : rdn q11EdgeS001G031082P08AtanRatio = q11EdgeS001G031082P08AtanDown := by
  have hBridge1 : q11EdgeS001G031082P08AtanRatio = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hInt2 : 0 < (230436114832663894159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119962747119 : Int) * 230436114832663894159 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174787819722101822079 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((119962747119 : Int)+1) * 230436114832663894159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55648295110562072079 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P08AtanRatio) = N3.frac (119962747119) 1099511627776 := root129_rdn_cert (119962747119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119962747119 : Int) * 1099511627776 = (119962747119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P08AtanRatio) = q11EdgeS001G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P08AtanUp_exact : rup q11EdgeS001G031082P08AtanRatio = q11EdgeS001G031082P08AtanUp := by
  have hBridge1 : q11EdgeS001G031082P08AtanRatio = N3.frac (25141843590000000000) (230436114832663894159) := rfl
  have hInt2 : 0 < (230436114832663894159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119962747120 : Int)-1) * 230436114832663894159 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174787819722101822078 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (119962747120 : Int) * 230436114832663894159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55648295110562072080 rfl
  have hBridge5 : (rup q11EdgeS001G031082P08AtanRatio) = N3.frac (119962747120) 1099511627776 := root129_rup_cert (119962747120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P08AtanUp = N3.frac (7497671695) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119962747120 : Int) * 68719476736 = (7497671695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P08AtanRatio) = q11EdgeS001G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P08AtanH0 : Rat := ((990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G031082P08AtanH1 : Rat := ((816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G031082P08AtanH2 : Rat := ((134901039286178439314290681816768464834345680806919089927622719513111762877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G031082P08AtanH3 : Rat := ((15929120527563121635372779590799410268556056235975 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G031082P08AtanH4 : Rat := ((13168664469493886636566487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P08AtanP1 : Rat := ((14391060696337142800161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082P08AtanP2 : Rat := ((207102627965659689416786364411812399981625921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082P08AtanP3 : Rat := ((2980426489424738753990525746155143519396729304152728123955560573281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082P08AtanP4 : Rat := ((42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082P08AtanP5 : Rat := ((617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082P08AtanP6 : Rat := ((8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082P08AtanH6_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 6 0 = q11EdgeS001G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P08AtanH5_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 5 1 = q11EdgeS001G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14391060696337142800161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH6)) = q11EdgeS001G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 5 0 q11EdgeS001G031082P08AtanH6 q11EdgeS001G031082P08AtanH5 q11EdgeS001G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0ea6bad2fc511a9 : q11EdgeS001G031082P08AtanH4 = N3.frac (13168664469493886636566487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanH4_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 4 2 = q11EdgeS001G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH4 = N3.frac (13168664469493886636566487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0ea6bad2fc511a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14391060696337142800161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14391060696337142800161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH5) = N3.frac (-14391060696337142800161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14391060696337142800161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168664469493886636566487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH5)) = N3.frac (13168664469493886636566487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168664469493886636566487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168664469493886636566487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH5)) = q11EdgeS001G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 4 1 q11EdgeS001G031082P08AtanH5 q11EdgeS001G031082P08AtanH4 q11EdgeS001G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32205bdba2a970f6 : q11EdgeS001G031082P08AtanH3 = N3.frac (15929120527563121635372779590799410268556056235975) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanH3_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 3 3 = q11EdgeS001G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH3 = N3.frac (15929120527563121635372779590799410268556056235975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32205bdba2a970f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH4 = N3.frac (13168664469493886636566487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0ea6bad2fc511a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14391060696337142800161 : Int) * (13168664469493886636566487 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21056783296687209266821938439957563951314533823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH4) = N3.frac (-21056783296687209266821938439957563951314533823) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21056783296687209266821938439957563951314533823 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15929120527563121635372779590799410268556056235975 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH4)) = N3.frac (15929120527563121635372779590799410268556056235975) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15929120527563121635372779590799410268556056235975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15929120527563121635372779590799410268556056235975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH4)) = q11EdgeS001G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 3 2 q11EdgeS001G031082P08AtanH4 q11EdgeS001G031082P08AtanH3 q11EdgeS001G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b0b3bf5d7b16cccf : q11EdgeS001G031082P08AtanH2 = N3.frac (134901039286178439314290681816768464834345680806919089927622719513111762877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanH2_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 2 4 = q11EdgeS001G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH2 = N3.frac (134901039286178439314290681816768464834345680806919089927622719513111762877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0b3bf5d7b16cccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH3 = N3.frac (15929120527563121635372779590799410268556056235975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32205bdba2a970f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14391060696337142800161 : Int) * (15929120527563121635372779590799410268556056235975 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-229236940351430812724645148087252176874115850500713969548191597283991975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH3) = N3.frac (-229236940351430812724645148087252176874115850500713969548191597283991975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-229236940351430812724645148087252176874115850500713969548191597283991975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134901039286178439314290681816768464834345680806919089927622719513111762877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH3)) = N3.frac (134901039286178439314290681816768464834345680806919089927622719513111762877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134901039286178439314290681816768464834345680806919089927622719513111762877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134901039286178439314290681816768464834345680806919089927622719513111762877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH3)) = q11EdgeS001G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 2 3 q11EdgeS001G031082P08AtanH3 q11EdgeS001G031082P08AtanH2 q11EdgeS001G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84cc94a025a28673 : q11EdgeS001G031082P08AtanH1 = N3.frac (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanH1_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 1 5 = q11EdgeS001G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH1 = N3.frac (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84cc94a025a28673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH2 = N3.frac (134901039286178439314290681816768464834345680806919089927622719513111762877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0b3bf5d7b16cccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14391060696337142800161 : Int) * (134901039286178439314290681816768464834345680806919089927622719513111762877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1941369044366355348188081089867463297221025484896267441742981419463339441873078976682898829423197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH2) = N3.frac (-1941369044366355348188081089867463297221025484896267441742981419463339441873078976682898829423197) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1941369044366355348188081089867463297221025484896267441742981419463339441873078976682898829423197 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH2)) = N3.frac (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH2)) = q11EdgeS001G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 1 4 q11EdgeS001G031082P08AtanH2 q11EdgeS001G031082P08AtanH1 q11EdgeS001G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8bae30bf1a92cab : q11EdgeS001G031082P08AtanH0 = N3.frac (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanH0_exact : hsum (-q11EdgeS001G031082P08AtanDown ^ 2) 0 6 = q11EdgeS001G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge8 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (-14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P08AtanH0 = N3.frac (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8bae30bf1a92cab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P08AtanH1 = N3.frac (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84cc94a025a28673
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14391060696337142800161 : Int) * (816530901696451315677519113605675174230378164652622514104382074753164576099927374828791706982312169 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3916915255582842588780053916134574065082787751990001199531071861201487907484687513478495385074139362184880454651628486403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH1) = N3.frac (-3916915255582842588780053916134574065082787751990001199531071861201487907484687513478495385074139362184880454651628486403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3916915255582842588780053916134574065082787751990001199531071861201487907484687513478495385074139362184880454651628486403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH1)) = N3.frac (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P08AtanDown ^ 2)) * q11EdgeS001G031082P08AtanH1)) = q11EdgeS001G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P08AtanDown ^ 2) 0 5 q11EdgeS001G031082P08AtanH1 q11EdgeS001G031082P08AtanH0 q11EdgeS001G031082P08AtanH1_exact hBridge33
theorem q11EdgeS001G031082P08AtanP0_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e38d7df250924942 : q11EdgeS001G031082P08AtanP1 = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP1_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP1 = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e38d7df250924942
  have hBridge2 : q11EdgeS001G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP0 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14391060696337142800161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14391060696337142800161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP0 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 0 q11EdgeS001G031082P08AtanP0 q11EdgeS001G031082P08AtanP1 q11EdgeS001G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_440ca53ab88f5ded : q11EdgeS001G031082P08AtanP2 = N3.frac (207102627965659689416786364411812399981625921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP2_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP2 = N3.frac (207102627965659689416786364411812399981625921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_440ca53ab88f5ded
  have hBridge2 : q11EdgeS001G031082P08AtanP1 = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e38d7df250924942
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14391060696337142800161 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (207102627965659689416786364411812399981625921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP1 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (207102627965659689416786364411812399981625921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207102627965659689416786364411812399981625921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (207102627965659689416786364411812399981625921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP1 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 1 q11EdgeS001G031082P08AtanP1 q11EdgeS001G031082P08AtanP2 q11EdgeS001G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d4444cffd472280 : q11EdgeS001G031082P08AtanP3 = N3.frac (2980426489424738753990525746155143519396729304152728123955560573281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP3_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP3 = N3.frac (2980426489424738753990525746155143519396729304152728123955560573281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d4444cffd472280
  have hBridge2 : q11EdgeS001G031082P08AtanP2 = N3.frac (207102627965659689416786364411812399981625921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_440ca53ab88f5ded
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207102627965659689416786364411812399981625921 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2980426489424738753990525746155143519396729304152728123955560573281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP2 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (2980426489424738753990525746155143519396729304152728123955560573281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2980426489424738753990525746155143519396729304152728123955560573281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2980426489424738753990525746155143519396729304152728123955560573281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP2 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 2 q11EdgeS001G031082P08AtanP2 q11EdgeS001G031082P08AtanP3 q11EdgeS001G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6163508217cdc4c : q11EdgeS001G031082P08AtanP4 = N3.frac (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP4_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP4 = N3.frac (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6163508217cdc4c
  have hBridge2 : q11EdgeS001G031082P08AtanP3 = N3.frac (2980426489424738753990525746155143519396729304152728123955560573281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d4444cffd472280
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2980426489424738753990525746155143519396729304152728123955560573281 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP3 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP3 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 3 q11EdgeS001G031082P08AtanP3 q11EdgeS001G031082P08AtanP4 q11EdgeS001G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b1cc33a2b11937d : q11EdgeS001G031082P08AtanP5 = N3.frac (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP5_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP5 = N3.frac (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b1cc33a2b11937d
  have hBridge2 : q11EdgeS001G031082P08AtanP4 = N3.frac (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6163508217cdc4c
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42891498510282446864939743699455618983152693685606001020897659622109140858778406779098241 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP4 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP4 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 4 q11EdgeS001G031082P08AtanP4 q11EdgeS001G031082P08AtanP5 q11EdgeS001G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_84eb14560e468156 : q11EdgeS001G031082P08AtanP6 = N3.frac (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanP6_exact : (q11EdgeS001G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P08AtanP6 = N3.frac (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84eb14560e468156
  have hBridge2 : q11EdgeS001G031082P08AtanP5 = N3.frac (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b1cc33a2b11937d
  have hBridge3 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119962747119 : Int) * (119962747119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14391060696337142800161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P08AtanDown ^ 2) = (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanDown) := pow_two q11EdgeS001G031082P08AtanDown
  have hBridge10 : (q11EdgeS001G031082P08AtanDown ^ 2) = N3.frac (14391060696337142800161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (617254158418328832847600750148601875912172340860777508866571294590491931277902957226063178697143221937249616801 : Int) * (14391060696337142800161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P08AtanP5 * (q11EdgeS001G031082P08AtanDown ^ 2)) = N3.frac (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P08AtanP5 * (q11EdgeS001G031082P08AtanDown ^ 2)) = q11EdgeS001G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P08AtanDown ^ 2) 5 q11EdgeS001G031082P08AtanP5 q11EdgeS001G031082P08AtanP6 q11EdgeS001G031082P08AtanP5_exact hBridge19
def q11EdgeS001G031082P08AtanSeries : QI := ⟨((1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Rat) / (5005 * 2 ^ 520)), ((1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G031082P08AtanShifted : QI := ⟨((1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Rat) / (5005 * 2 ^ 520)), ((1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G031082P08AtanPositive : QI := ⟨((479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G031082P08AtanValue : QI := ⟨((1607618720265 : Rat) / 1099511627776), ((1607618720267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_805fc7e32ad7b9c3 : q11EdgeS001G031082P08AtanSeries.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_376c6df160e8cab6 : q11EdgeS001G031082P08AtanSeries.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanSeries_exact : atser q11EdgeS001G031082P08AtanRatio = q11EdgeS001G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P08AtanRatio q11EdgeS001G031082P08AtanDown q11EdgeS001G031082P08AtanUp q11EdgeS001G031082P08AtanH0 q11EdgeS001G031082P08AtanP6 q11EdgeS001G031082P08AtanSeries
    q11EdgeS001G031082P08AtanDown_exact q11EdgeS001G031082P08AtanUp_exact q11EdgeS001G031082P08AtanH0_exact q11EdgeS001G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08AtanDown = N3.frac (119962747119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P08AtanUp = N3.frac (7497671695) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G031082P08AtanH0 = N3.frac (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8bae30bf1a92cab
  have hBridge7 : q11EdgeS001G031082P08AtanP6 = N3.frac (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84eb14560e468156
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119962747119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119962747119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (119962747119 : Int) * (990249287807876964428748827305024997551853942487261051240272780406947846568999172418934965627778925740637840754856156463357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (118793024898066194140031353863560516059286648592222467368874944864537702428578459505812974808912200350261617072237001169033993180818483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) = N3.frac (118793024898066194140031353863560516059286648592222467368874944864537702428578459505812974808912200350261617072237001169033993180818483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119962747119 : Int) * (8882942058864672387776837786895983648067196295844057254952722352257951699103943582555675979824499857860209328301118172335113371104961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) = N3.frac (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat)) = N3.frac (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((118793024898066194140031353863560516059286648592222467368874944864537702428578459505812974808912200350261617072237001169033993180818483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) - ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat))) = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((118793024898066194140031353863560516059286648592222467368874944864537702428578459505812974808912200350261617072237001169033993180818483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1065622131880311905897654698034886498329844162357674151134850741844539498336522762889769457305789022449135736103391889192772667062060038049357359 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1866955414862554678092461536377521594728013336364716039073974598217074134323524467839094015511593003867379647356791876597594478020575056815776392357498298246319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) + ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat))) = N3.frac (1866955414862554678092461536377521594728013336364716039073974598217074134323524467839094015511593003867379647356791876597594478020575056815776392357498298246319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7497671695 : Int) * 1099511627776 - (119962747119 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082P08AtanUp - q11EdgeS001G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1866955414862554678092461536377521594728013336364716039073974598217074134323524467839094015511593003867379647356791876597594478020575056815776392357498298246319 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) + ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P08AtanUp - q11EdgeS001G031082P08AtanDown)) = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P08AtanSeries.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_805fc7e32ad7b9c3
  have hBridge52 : q11EdgeS001G031082P08AtanSeries.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376c6df160e8cab6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) - ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat))) = q11EdgeS001G031082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanH0) + ((q11EdgeS001G031082P08AtanDown * q11EdgeS001G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P08AtanUp - q11EdgeS001G031082P08AtanDown)) = q11EdgeS001G031082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d783fffd5cea504 : q11EdgeS001G031082P08AtanShifted.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_517594a5517fc224 : q11EdgeS001G031082P08AtanShifted.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanShifted_exact : atanS q11EdgeS001G031082P08AtanReduced = q11EdgeS001G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P08AtanReduced q11EdgeS001G031082P08AtanRatio q11EdgeS001G031082P08AtanIndex q11EdgeS001G031082P08AtanSeries q11EdgeS001G031082P08AtanShifted
    q11EdgeS001G031082P08AtanIndex_exact q11EdgeS001G031082P08AtanRatio_exact q11EdgeS001G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08AtanSeries.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_805fc7e32ad7b9c3
  have hBridge5 : q11EdgeS001G031082P08AtanSeries.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376c6df160e8cab6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P08AtanSeries.lo) = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P08AtanSeries.hi) = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P08AtanShifted.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d783fffd5cea504
  have hBridge17 : q11EdgeS001G031082P08AtanShifted.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_517594a5517fc224
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P08AtanSeries.lo) = q11EdgeS001G031082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P08AtanSeries.hi) = q11EdgeS001G031082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e2c4f0e59286ea2 : q11EdgeS001G031082P08AtanPositive.lo = N3.frac (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96acc654f128b44f : q11EdgeS001G031082P08AtanPositive.hi = N3.frac (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P08AtanPositive_exact : atanP q11EdgeS001G031082P08AtanMagnitude = q11EdgeS001G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P08AtanMagnitude q11EdgeS001G031082P08AtanReduced q11EdgeS001G031082P08AtanShifted q11EdgeS001G031082P08AtanPositive
    q11EdgeS001G031082P08AtanReduced_exact q11EdgeS001G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08AtanMagnitude = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (230436114832663894159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205294271242663894158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P08AtanShifted.lo = N3.frac (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d783fffd5cea504
  have hBridge24 : q11EdgeS001G031082P08AtanShifted.hi = N3.frac (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_517594a5517fc224
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1866955414878179029586793077495586488863128133724987772778012778827124214906449453391886942440295135913212424672446810387857118168166773934051230225456280577199 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P08AtanShifted.hi) = N3.frac (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1866955414861734149050913696209980400610526473761002059068959189120700299252304172425374892984167881385254189809506042080794866265896621862138606128200293079889 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P08AtanShifted.lo) = N3.frac (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P08AtanPositive.lo = N3.frac (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e2c4f0e59286ea2
  have hBridge46 : q11EdgeS001G031082P08AtanPositive.hi = N3.frac (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96acc654f128b44f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P08AtanShifted.hi) = q11EdgeS001G031082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P08AtanShifted.lo) = q11EdgeS001G031082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P08AtanValue_exact : atanI q11EdgeS001G031082P08AtanArgument = q11EdgeS001G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P08AtanArgument q11EdgeS001G031082P08AtanMagnitude q11EdgeS001G031082P08AtanPositive q11EdgeS001G031082P08AtanValue
    q11EdgeS001G031082P08AtanMagnitude_exact q11EdgeS001G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08AtanArgument = N3.frac (230436114832663894159) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (230436114832663894159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230436114832663894159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P08AtanPositive.lo = N3.frac (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e2c4f0e59286ea2
  have hBridge10 : q11EdgeS001G031082P08AtanPositive.hi = N3.frac (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96acc654f128b44f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1607618720265 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 298299407323904524470362147361743635984812182249754828323491536663328091115012851795620841654239784378753395831639495250147560324893843096369632864481212408901416527748661248 rfl
  have hInt13 : (479087828718224269066179525209777836532516937721019211384742053138492465795952970971701374944455707489662222486969050873125481149430888390709625617203977185370545772829156173 : Int) * 1099511627776 < ((1607618720265 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29366992526499276717958141290699039152073686559155957103785929283094901905095071148194494587583221752050361249529267857875087055349284748268552747215325191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P08AtanPositive.lo) = N3.frac (1607618720265) 1099511627776 := root129_rdn_cert (1607618720265 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1607618720267 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 315507150330670968835851482297841343293319124495962306664364766229668472063511471562831089566327350556807119320221221773283218931140339488437251767850295487319828135344603135 rfl
  have hInt17 : (479087828718537930271886601511504947248598799097066186450738936509835449510804226483930744270825764135630502561407474381315935098377956725443628931643797322451974921102482611 : Int) * 1099511627776 ≤ (1607618720267 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12159249519732832352468806354601331843566744312948478762912699716754520956596451380984246675495655573996637760947541334739428449102788356200933843846242112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G031082P08AtanPositive.hi) = N3.frac (1607618720267) 1099511627776 := root129_rup_cert (1607618720267 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P08AtanValue.lo = N3.frac (1607618720265) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P08AtanValue.hi = N3.frac (1607618720267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607618720265 : Int) * 1099511627776 = (1607618720265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P08AtanPositive.lo) = q11EdgeS001G031082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607618720267 : Int) * 1099511627776 = (1607618720267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P08AtanPositive.hi) = q11EdgeS001G031082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P08 : EV := ⟨⟨((-878955588211 : Rat) / 1099511627776), ((-878955586149 : Rat) / 1099511627776)⟩, ⟨((39737515539 : Rat) / 274877906944), ((79475031975 : Rat) / 549755813888)⟩, ⟨((1607618720265 : Rat) / 1099511627776), ((1607618720267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P08AtU_exact : edge q11EdgeS001G031082P08U q11EdgeS001G031082Y = q11EdgeS001G031082P08 := by
  refine q11Edge082_exact q11EdgeS001G031082P08U q11EdgeS001G031082Y q11EdgeS001G031082P08LogArgument q11EdgeS001G031082P08AtanArgument q11EdgeS001G031082P08LogValue q11EdgeS001G031082P08AtanValue q11EdgeS001G031082P08
    q11EdgeS001G031082P08LogArgument_exact q11EdgeS001G031082P08AtanArgument_exact q11EdgeS001G031082P08LogValue_exact q11EdgeS001G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P08U = N3.frac (230436114832663894159) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (230436114832663894159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230436114832663894159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P08LogValue.lo = N3.frac (39737515539) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G031082P08LogValue.hi = N3.frac (79475031975) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39737515539 : Int) * (274877906944 : Int) = (39737515539 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) = N3.frac (39737515539) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79475031975 : Int) * (549755813888 : Int) = (79475031975 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) = N3.frac (79475031975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P08AtanValue.lo = N3.frac (1607618720265) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P08AtanValue.hi = N3.frac (1607618720267) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39737515539 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235140391405 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235140391405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11028249457091300667009531904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230436114832663894159 : Int) * (-235140391405 : Int) * (11028249457091300667009531904000 : Int) = (-10836967647120022830271750660679 : Int) * 200602689021094205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10836967647120022830271750660679) (11028249457091300667009531904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1607618720265 : Int) * (344632795534103145844047872 : Int) = (63153903776966552111484375 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.lo) = N3.frac (63153903776966552111484375) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11028249457091300667009531904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11028249457091300667009531904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10836967647120022830271750660679 : Int) * 344632795534103145844047872 + (63153903776966552111484375 : Int) * 11028249457091300667009531904000) * (11028249457091300667009531904000 : Int) = (-8816042726257093162704250660679 : Int) * 11028249457091300667009531904000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.lo)) = N3.frac (-8816042726257093162704250660679) (11028249457091300667009531904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79475031975 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470280781913 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470280781913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230436114832663894159 : Int) * (-470280781913 : Int) * (110282494570913006670095319040000 : Int) = (-108369676264499033297817993546167 : Int) * 200602689021094205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108369676264499033297817993546167) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1607618720267 : Int) * (344632795534103145844047872 : Int) = (63153903777045120372703125 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.hi) = N3.frac (63153903777045120372703125) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108369676264499033297817993546167 : Int) * 344632795534103145844047872 + (63153903777045120372703125 : Int) * 110282494570913006670095319040000) * (110282494570913006670095319040000 : Int) = (-88160427055844594778552993546167 : Int) * 110282494570913006670095319040000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.hi)) = N3.frac (-88160427055844594778552993546167) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11028249457091300667009531904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-878955588211 : Int) * 11028249457091300667009531904000 ≤ (-8816042726257093162704250660679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5624303711389099026600056324096 rfl
  have hInt80 : (-8816042726257093162704250660679 : Int) * 1099511627776 < ((-878955588211 : Int)+1) * 11028249457091300667009531904000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5403945745702201640409475579903 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.lo))) = N3.frac (-878955588211) 1099511627776 := root129_rdn_cert (-878955588211 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110282494570913006670095319040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-878955586149 : Int)-1) * 110282494570913006670095319040000 < (-88160427055844594778552993546167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62032858914578635350754520465407 rfl
  have hInt84 : (-88160427055844594778552993546167 : Int) * 1099511627776 ≤ (-878955586149 : Int) * 110282494570913006670095319040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48249635656334371319340798574592 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.hi))) = N3.frac (-878955586149) 1099511627776 := root129_rup_cert (-878955586149 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P08.g.lo = N3.frac (-878955588211) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-878955588211 : Int) * 1099511627776 = (-878955588211 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.lo))) = q11EdgeS001G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P08.g.hi = N3.frac (-878955586149) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-878955586149 : Int) * 1099511627776 = (-878955586149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P08AtanValue.hi))) = q11EdgeS001G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P08.l.lo = N3.frac (39737515539) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39737515539 : Int) * 274877906944 = (39737515539 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.lo) = q11EdgeS001G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P08.l.hi = N3.frac (79475031975) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79475031975 : Int) * 549755813888 = (79475031975 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P08LogValue.hi) = q11EdgeS001G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P08.a.lo = N3.frac (1607618720265) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607618720265 : Int) * 1099511627776 = (1607618720265 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P08AtanValue.lo = q11EdgeS001G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P08.a.hi = N3.frac (1607618720267) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607618720267 : Int) * 1099511627776 = (1607618720267 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P08AtanValue.hi = q11EdgeS001G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P08_exact : edge (q11EdgeS001G031082X - pinnedEdge 8) q11EdgeS001G031082Y = q11EdgeS001G031082P08 := by
  rw [q11EdgeS001G031082P08U_exact]
  exact q11EdgeS001G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
