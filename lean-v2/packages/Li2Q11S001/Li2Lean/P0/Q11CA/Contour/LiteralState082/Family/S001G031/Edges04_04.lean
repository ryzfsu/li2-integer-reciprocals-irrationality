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
def q11EdgeS001G031082P04U : Rat := ((330737459343210996659 : Rat) / 200602689021094205000)
def q11EdgeS001G031082P04LogArgument : Rat := ((110019379311906171077604087189664109162281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082P04AtanArgument : Rat := ((330737459343210996659 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082P04U_exact : q11EdgeS001G031082X - pinnedEdge 4 = q11EdgeS001G031082P04U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (24 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (330737459343210996659 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 4) = N3.frac (330737459343210996659) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P04U = N3.frac (330737459343210996659) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330737459343210996659 : Int) * 200602689021094205000 = (330737459343210996659 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 4) = q11EdgeS001G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P04LogArgument_exact : q11EdgeS001G031082P04U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P04LogArgument := by
  have hBridge1 : q11EdgeS001G031082P04U = N3.frac (330737459343210996659) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330737459343210996659 : Int) * (330737459343210996659 : Int) * (40241438842493829491079455484582025000000 : Int) = (109387267012802146989504087189664109162281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082P04U * q11EdgeS001G031082P04U) = N3.frac (109387267012802146989504087189664109162281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04U ^ 2) = (q11EdgeS001G031082P04U * q11EdgeS001G031082P04U) := pow_two q11EdgeS001G031082P04U
  have hBridge8 : (q11EdgeS001G031082P04U ^ 2) = N3.frac (109387267012802146989504087189664109162281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109387267012802146989504087189664109162281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P04U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P04LogArgument = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 = (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P04U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P04AtanArgument_exact : q11EdgeS001G031082P04U / q11EdgeS001G031082Y = q11EdgeS001G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P04U = N3.frac (330737459343210996659) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330737459343210996659 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (330737459343210996659 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P04U / q11EdgeS001G031082Y) = N3.frac (330737459343210996659) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P04AtanArgument = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330737459343210996659 : Int) * 25141843590000000000 = (330737459343210996659 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P04U / q11EdgeS001G031082Y) = q11EdgeS001G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P04LogK : Int := 2
def q11EdgeS001G031082P04LogDown : Rat := ((375755658575 : Rat) / 549755813888)
def q11EdgeS001G031082P04LogUp : Rat := ((751511317151 : Rat) / 1099511627776)
def q11EdgeS001G031082P04LogY : Rat := ((-174000155313 : Rat) / 925511472463)
theorem q11EdgeS001G031082P04LogK_exact : logRed q11EdgeS001G031082P04LogArgument = q11EdgeS001G031082P04LogK := by
  have hBridge1 : q11EdgeS001G031082P04LogArgument = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1985976736532258911116478421626928955879 : Int) * 110019379311906171077604087189664109162281 + (5429625136823849694075852270002387646748 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P04LogArgument.num = (110019379311906171077604087189664109162281 : Int) ∧ q11EdgeS001G031082P04LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-1985976736532258911116478421626928955879) (5429625136823849694075852270002387646748) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110019379311906171077604087189664109162281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110019379311906171077604087189664109162281 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110019379311906171077604087189664109162281 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110019379311906171077604087189664109162281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P04LogArgument / pow2z (2 : Int)) = N3.frac (110019379311906171077604087189664109162281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160965755369975317964317821938328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160965755369975317964317821938328099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110019379311906171077604087189664109162281 : Int) * 3 ≤ (4 : Int) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313804883544182758624459026184320072513157 rfl
  have hBridge42 : (q11EdgeS001G031082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160965755369975317964317821938328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160965755369975317964317821938328099999999 rfl
  have hInt45 : (2 : Int) * 160965755369975317964317821938328100000000 ≤ (110019379311906171077604087189664109162281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8126627195767877304176617692336127486843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110019379311906171077604087189664109162281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G031082P04LogDown_exact : rdn (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK) = q11EdgeS001G031082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogArgument = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110019379311906171077604087189664109162281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK) = N3.frac (110019379311906171077604087189664109162281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751511317150 : Int) * 160965755369975317964317821938328100000000 ≤ (110019379311906171077604087189664109162281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4296212561458857886097407847623051117056 rfl
  have hInt18 : (110019379311906171077604087189664109162281 : Int) * 1099511627776 < ((751511317150 : Int)+1) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156669542808516460078220414090705048882943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK)) = N3.frac (751511317150) 1099511627776 := root129_rdn_cert (751511317150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P04LogDown = N3.frac (375755658575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751511317150 : Int) * 549755813888 = (375755658575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK)) = q11EdgeS001G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P04LogUp_exact : rup (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK) = q11EdgeS001G031082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogArgument = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110019379311906171077604087189664109162281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (110019379311906171077604087189664109162281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK) = N3.frac (110019379311906171077604087189664109162281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751511317151 : Int)-1) * 160965755369975317964317821938328100000000 < (110019379311906171077604087189664109162281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4296212561458857886097407847623051117055 rfl
  have hInt18 : (110019379311906171077604087189664109162281 : Int) * 1099511627776 ≤ (751511317151 : Int) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156669542808516460078220414090705048882944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK)) = N3.frac (751511317151) 1099511627776 := root129_rup_cert (751511317151 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P04LogUp = N3.frac (751511317151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751511317151 : Int) * 1099511627776 = (751511317151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P04LogArgument / pow2z q11EdgeS001G031082P04LogK)) = q11EdgeS001G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P04LogY_exact : logCoordinate q11EdgeS001G031082P04LogDown = q11EdgeS001G031082P04LogY := by
  have hBridge1 : q11EdgeS001G031082P04LogDown = N3.frac (375755658575) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((375755658575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174000155313 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P04LogDown - (1 : Rat)) = N3.frac (-174000155313) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((375755658575 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925511472463 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P04LogDown + (1 : Rat)) = N3.frac (925511472463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174000155313 : Int) * 549755813888 * (925511472463 : Int) = (-174000155313 : Int) * 549755813888 * (925511472463 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P04LogDown - (1 : Rat)) / (q11EdgeS001G031082P04LogDown + (1 : Rat))) = N3.frac (-174000155313) (925511472463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P04LogDown = ((q11EdgeS001G031082P04LogDown - (1 : Rat)) / (q11EdgeS001G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P04LogDown = N3.frac (-174000155313) (925511472463) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt23 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174000155313 : Int) * 925511472463 = (-174000155313 : Int) * 925511472463 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P04LogDown = q11EdgeS001G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P04LogH0 : Rat := ((179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988 : Rat) / 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865)
def q11EdgeS001G031082P04LogH1 : Rat := ((211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601 : Rat) / 621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755)
def q11EdgeS001G031082P04LogH2 : Rat := ((49649218919658408172341776174727321168360494838661084224271929390464110688 : Rat) / 241964453205820407977827620916417185092460533894269522734456638277311842465)
def q11EdgeS001G031082P04LogH3 : Rat := ((8299154681539320759711884927387217085766750400631 : Rat) / 56496032673608186385443052043960851608730736720397)
def q11EdgeS001G031082P04LogH4 : Rat := ((9694770828707467579301780 : Rat) / 84800577080402410321350531)
def q11EdgeS001G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P04LogP1 : Rat := ((30276054048948122127969 : Rat) / 856571485660630407286369)
def q11EdgeS001G031082P04LogP2 : Rat := ((916639448774827979885887368506568464812064961 : Rat) / 733714710046859563447312364207283787126373204161)
def q11EdgeS001G031082P04LogP3 : Rat := ((27752225494504705445680503915556688945282770288134616656488382994209 : Rat) / 628479099235897163578773041341343337902494893231868890219367891629381409)
def q11EdgeS001G031082P04LogP4 : Rat := ((840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521 : Rat) / 538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921)
def q11EdgeS001G031082P04LogP5 : Rat := ((25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849 : Rat) / 461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849)
def q11EdgeS001G031082P04LogP6 : Rat := ((770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681 : Rat) / 394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281)
theorem q11EdgeS001G031082P04LogH6_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 6 0 = q11EdgeS001G031082P04LogH6 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P04LogH5_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 5 1 = q11EdgeS001G031082P04LogH5 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 856571485660630407286369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH6)) = q11EdgeS001G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 5 0 q11EdgeS001G031082P04LogH6 q11EdgeS001G031082P04LogH5 q11EdgeS001G031082P04LogH6_exact hBridge32
theorem q11EdgeS001G031082P04LogH4_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 4 2 = q11EdgeS001G031082P04LogH4 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH4 = N3.frac (9694770828707467579301780) (84800577080402410321350531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9422286342266934480150059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (1 : Int) * (9422286342266934480150059 : Int) = (30276054048948122127969 : Int) * 856571485660630407286369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH5) = N3.frac (30276054048948122127969) (9422286342266934480150059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9422286342266934480150059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84800577080402410321350531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9422286342266934480150059 + (30276054048948122127969 : Int) * 9) * (84800577080402410321350531 : Int) = (9694770828707467579301780 : Int) * 9 * 9422286342266934480150059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH5)) = N3.frac (9694770828707467579301780) (84800577080402410321350531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84800577080402410321350531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84800577080402410321350531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9694770828707467579301780 : Int) * 84800577080402410321350531 = (9694770828707467579301780 : Int) * 84800577080402410321350531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH5)) = q11EdgeS001G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 4 1 q11EdgeS001G031082P04LogH5 q11EdgeS001G031082P04LogH4 q11EdgeS001G031082P04LogH5_exact hBridge32
theorem q11EdgeS001G031082P04LogH3_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 3 3 = q11EdgeS001G031082P04LogH3 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH3 = N3.frac (8299154681539320759711884927387217085766750400631) (56496032673608186385443052043960851608730736720397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH4 = N3.frac (9694770828707467579301780) (84800577080402410321350531) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84800577080402410321350531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8070861810515455197920436006280121658390105245771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (9694770828707467579301780 : Int) * (8070861810515455197920436006280121658390105245771 : Int) = (32613267289123651684492703015299346768092164980 : Int) * 856571485660630407286369 * 84800577080402410321350531 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH4) = N3.frac (32613267289123651684492703015299346768092164980) (8070861810515455197920436006280121658390105245771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8070861810515455197920436006280121658390105245771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56496032673608186385443052043960851608730736720397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8070861810515455197920436006280121658390105245771 + (32613267289123651684492703015299346768092164980 : Int) * 7) * (56496032673608186385443052043960851608730736720397 : Int) = (8299154681539320759711884927387217085766750400631 : Int) * 7 * 8070861810515455197920436006280121658390105245771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH4)) = N3.frac (8299154681539320759711884927387217085766750400631) (56496032673608186385443052043960851608730736720397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56496032673608186385443052043960851608730736720397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56496032673608186385443052043960851608730736720397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8299154681539320759711884927387217085766750400631 : Int) * 56496032673608186385443052043960851608730736720397 = (8299154681539320759711884927387217085766750400631 : Int) * 56496032673608186385443052043960851608730736720397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH4)) = q11EdgeS001G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 3 2 q11EdgeS001G031082P04LogH4 q11EdgeS001G031082P04LogH3 q11EdgeS001G031082P04LogH4_exact hBridge32
theorem q11EdgeS001G031082P04LogH2_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 2 4 = q11EdgeS001G031082P04LogH2 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH2 = N3.frac (49649218919658408172341776174727321168360494838661084224271929390464110688) (241964453205820407977827620916417185092460533894269522734456638277311842465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH3 = N3.frac (8299154681539320759711884927387217085766750400631) (56496032673608186385443052043960851608730736720397) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56496032673608186385443052043960851608730736720397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48392890641164081595565524183283437018492106778853904546891327655462368493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (8299154681539320759711884927387217085766750400631 : Int) * (48392890641164081595565524183283437018492106778853904546891327655462368493 : Int) = (251265655698865315355250398288776829973677611961435935476120347000348439 : Int) * 856571485660630407286369 * 56496032673608186385443052043960851608730736720397 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH3) = N3.frac (251265655698865315355250398288776829973677611961435935476120347000348439) (48392890641164081595565524183283437018492106778853904546891327655462368493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48392890641164081595565524183283437018492106778853904546891327655462368493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241964453205820407977827620916417185092460533894269522734456638277311842465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48392890641164081595565524183283437018492106778853904546891327655462368493 + (251265655698865315355250398288776829973677611961435935476120347000348439 : Int) * 5) * (241964453205820407977827620916417185092460533894269522734456638277311842465 : Int) = (49649218919658408172341776174727321168360494838661084224271929390464110688 : Int) * 5 * 48392890641164081595565524183283437018492106778853904546891327655462368493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH3)) = N3.frac (49649218919658408172341776174727321168360494838661084224271929390464110688) (241964453205820407977827620916417185092460533894269522734456638277311842465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241964453205820407977827620916417185092460533894269522734456638277311842465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241964453205820407977827620916417185092460533894269522734456638277311842465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49649218919658408172341776174727321168360494838661084224271929390464110688 : Int) * 241964453205820407977827620916417185092460533894269522734456638277311842465 = (49649218919658408172341776174727321168360494838661084224271929390464110688 : Int) * 241964453205820407977827620916417185092460533894269522734456638277311842465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH3)) = q11EdgeS001G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 2 3 q11EdgeS001G031082P04LogH3 q11EdgeS001G031082P04LogH2 q11EdgeS001G031082P04LogH3_exact hBridge32
theorem q11EdgeS001G031082P04LogH1_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 1 5 = q11EdgeS001G031082P04LogH1 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH1 = N3.frac (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601) (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH2 = N3.frac (49649218919658408172341776174727321168360494838661084224271929390464110688) (241964453205820407977827620916417185092460533894269522734456638277311842465) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241964453205820407977827620916417185092460533894269522734456638277311842465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (49649218919658408172341776174727321168360494838661084224271929390464110688 : Int) * (207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585 : Int) = (1503182435499635658617569779397306932272276421787796877609682276180436548327542610746029716632672 : Int) * 856571485660630407286369 * 241964453205820407977827620916417185092460533894269522734456638277311842465 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH2) = N3.frac (1503182435499635658617569779397306932272276421787796877609682276180436548327542610746029716632672) (207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585 + (1503182435499635658617569779397306932272276421787796877609682276180436548327542610746029716632672 : Int) * 3) * (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 : Int) = (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601 : Int) * 3 * 207259851159571672775058361713788421708225697765347286094646183719832757533267024925408348269859585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH2)) = N3.frac (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601) (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601 : Int) * 621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 = (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601 : Int) * 621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH2)) = q11EdgeS001G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 1 4 q11EdgeS001G031082P04LogH2 q11EdgeS001G031082P04LogH1 q11EdgeS001G031082P04LogH2_exact hBridge32
theorem q11EdgeS001G031082P04LogH0_exact : hsum (q11EdgeS001G031082P04LogY ^ 2) 0 6 = q11EdgeS001G031082P04LogH0 := by
  have hBridge1 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt2 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge6 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge8 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P04LogH0 = N3.frac (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988) (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P04LogH1 = N3.frac (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601) (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755) := rfl
  have hInt19 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30276054048948122127969 : Int) * (211769398466070579750911071051980342505042527030710676727475230548374067178249652757646437419757601 : Int) * (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) = (2137180584623994806477881295643501464589501272889245261764298152165685265695510877431264401533515286739123738114760814123 : Int) * 856571485660630407286369 * 621779553478715018325175085141365265124677093296041858283938551159498272599801074776225044809578755 := rfl
  have hBridge23 : ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH1) = N3.frac (2137180584623994806477881295643501464589501272889245261764298152165685265695510877431264401533515286739123738114760814123) (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 + (2137180584623994806477881295643501464589501272889245261764298152165685265695510877431264401533515286739123738114760814123 : Int) * 1) * (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) = (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988 : Int) * 1 * 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH1)) = N3.frac (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988) (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988 : Int) * 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 = (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988 : Int) * 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P04LogY ^ 2) * q11EdgeS001G031082P04LogH1)) = q11EdgeS001G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 0 5 q11EdgeS001G031082P04LogH1 q11EdgeS001G031082P04LogH0 q11EdgeS001G031082P04LogH1_exact hBridge32
theorem q11EdgeS001G031082P04LogP0_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P04LogP0 := by
  have hBridge1 : q11EdgeS001G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P04LogP1_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P04LogP1 := by
  have hBridge1 : q11EdgeS001G031082P04LogP1 = N3.frac (30276054048948122127969) (856571485660630407286369) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30276054048948122127969 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 1 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP0 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30276054048948122127969 : Int) * 856571485660630407286369 = (30276054048948122127969 : Int) * 856571485660630407286369 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP0 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 0 q11EdgeS001G031082P04LogP0 q11EdgeS001G031082P04LogP1 q11EdgeS001G031082P04LogP0_exact hBridge19
theorem q11EdgeS001G031082P04LogP2_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P04LogP2 := by
  have hBridge1 : q11EdgeS001G031082P04LogP2 = N3.frac (916639448774827979885887368506568464812064961) (733714710046859563447312364207283787126373204161) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP1 = N3.frac (30276054048948122127969) (856571485660630407286369) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (733714710046859563447312364207283787126373204161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30276054048948122127969 : Int) * (30276054048948122127969 : Int) * (733714710046859563447312364207283787126373204161 : Int) = (916639448774827979885887368506568464812064961 : Int) * 856571485660630407286369 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP1 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (916639448774827979885887368506568464812064961) (733714710046859563447312364207283787126373204161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (733714710046859563447312364207283787126373204161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (733714710046859563447312364207283787126373204161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (916639448774827979885887368506568464812064961 : Int) * 733714710046859563447312364207283787126373204161 = (916639448774827979885887368506568464812064961 : Int) * 733714710046859563447312364207283787126373204161 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP1 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 1 q11EdgeS001G031082P04LogP1 q11EdgeS001G031082P04LogP2 q11EdgeS001G031082P04LogP1_exact hBridge19
theorem q11EdgeS001G031082P04LogP3_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P04LogP3 := by
  have hBridge1 : q11EdgeS001G031082P04LogP3 = N3.frac (27752225494504705445680503915556688945282770288134616656488382994209) (628479099235897163578773041341343337902494893231868890219367891629381409) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP2 = N3.frac (916639448774827979885887368506568464812064961) (733714710046859563447312364207283787126373204161) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (733714710046859563447312364207283787126373204161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628479099235897163578773041341343337902494893231868890219367891629381409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916639448774827979885887368506568464812064961 : Int) * (30276054048948122127969 : Int) * (628479099235897163578773041341343337902494893231868890219367891629381409 : Int) = (27752225494504705445680503915556688945282770288134616656488382994209 : Int) * 733714710046859563447312364207283787126373204161 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP2 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (27752225494504705445680503915556688945282770288134616656488382994209) (628479099235897163578773041341343337902494893231868890219367891629381409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628479099235897163578773041341343337902494893231868890219367891629381409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628479099235897163578773041341343337902494893231868890219367891629381409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27752225494504705445680503915556688945282770288134616656488382994209 : Int) * 628479099235897163578773041341343337902494893231868890219367891629381409 = (27752225494504705445680503915556688945282770288134616656488382994209 : Int) * 628479099235897163578773041341343337902494893231868890219367891629381409 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP2 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 2 q11EdgeS001G031082P04LogP2 q11EdgeS001G031082P04LogP3 q11EdgeS001G031082P04LogP2_exact hBridge19
theorem q11EdgeS001G031082P04LogP4_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P04LogP4 := by
  have hBridge1 : q11EdgeS001G031082P04LogP4 = N3.frac (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521) (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP3 = N3.frac (27752225494504705445680503915556688945282770288134616656488382994209) (628479099235897163578773041341343337902494893231868890219367891629381409) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (628479099235897163578773041341343337902494893231868890219367891629381409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27752225494504705445680503915556688945282770288134616656488382994209 : Int) * (30276054048948122127969 : Int) * (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 : Int) = (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521 : Int) * 628479099235897163578773041341343337902494893231868890219367891629381409 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP3 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521) (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521 : Int) * 538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 = (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521 : Int) * 538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP3 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 3 q11EdgeS001G031082P04LogP3 q11EdgeS001G031082P04LogP4 q11EdgeS001G031082P04LogP3_exact hBridge19
theorem q11EdgeS001G031082P04LogP5_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P04LogP5 := by
  have hBridge1 : q11EdgeS001G031082P04LogP5 = N3.frac (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849) (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP4 = N3.frac (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521) (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (840227879050220488155468199330112084427019112492785505361620933432677592583429308883931521 : Int) * (30276054048948122127969 : Int) * (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 : Int) = (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849 : Int) * 538337275739147202013138601853995900540845968221681262583496581090474694891602662143917787713921 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP4 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849) (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849 : Int) * 461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 = (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849 : Int) * 461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP4 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 4 q11EdgeS001G031082P04LogP4 q11EdgeS001G031082P04LogP5 q11EdgeS001G031082P04LogP4_exact hBridge19
theorem q11EdgeS001G031082P04LogP6_exact : (q11EdgeS001G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P04LogP6 := by
  have hBridge1 : q11EdgeS001G031082P04LogP6 = N3.frac (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681) (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281) := rfl
  have hBridge2 : q11EdgeS001G031082P04LogP5 = N3.frac (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849) (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849) := rfl
  have hBridge3 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hInt4 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge8 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge10 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge9.trans hBridge8
  have hInt11 : (461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25438784679557521050375873633512315330862744291146793517415522750999696060683756079838902297033363158121394810849 : Int) * (30276054048948122127969 : Int) * (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 : Int) = (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681 : Int) * 461124360066377765190976270915895840693701488780865872440400480755574688091904140282307378615861329570163822745694842849 * 856571485660630407286369 := rfl
  have hBridge15 : (q11EdgeS001G031082P04LogP5 * (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681) (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681 : Int) * 394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 = (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681 : Int) * 394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 := rfl
  have hBridge19 : (q11EdgeS001G031082P04LogP5 * (q11EdgeS001G031082P04LogY ^ 2)) = q11EdgeS001G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04LogY ^ 2) 5 q11EdgeS001G031082P04LogP5 q11EdgeS001G031082P04LogP6 q11EdgeS001G031082P04LogP5_exact hBridge19
def q11EdgeS001G031082P04LogPositive : QI := ⟨((69115248933 : Rat) / 68719476736), ((552921992301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082P04LogPositive_exact : logPos q11EdgeS001G031082P04LogArgument q11EdgeS001G031082P04LogK = q11EdgeS001G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P04LogArgument q11EdgeS001G031082P04LogK q11EdgeS001G031082P04LogDown q11EdgeS001G031082P04LogUp q11EdgeS001G031082P04LogY q11EdgeS001G031082P04LogH0 q11EdgeS001G031082P04LogP6 q11EdgeS001G031082P04LogPositive
    q11EdgeS001G031082P04LogDown_exact q11EdgeS001G031082P04LogUp_exact q11EdgeS001G031082P04LogY_exact q11EdgeS001G031082P04LogH0_exact q11EdgeS001G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04LogDown = N3.frac (375755658575) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P04LogUp = N3.frac (751511317151) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P04LogY = N3.frac (-174000155313) (925511472463) := rfl
  have hBridge7 : q11EdgeS001G031082P04LogH0 = N3.frac (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988) (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865) := rfl
  have hBridge8 : q11EdgeS001G031082P04LogP6 = N3.frac (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681) (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (375755658575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375755658574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925511472463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925511472462 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174000155313 : Int) * 1 < (0 : Int) * 925511472463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174000155312 rfl
  have hBridge16 : q11EdgeS001G031082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P04LogY) = N3.frac (174000155313) (925511472463) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174000155313) (925511472463))
  have hInt18 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174000155313 : Int) * (179670059210179434405003745598263400131664574453522606151318483243061940181078604886119605168640127171252195495207275310988 : Int) * (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) = (-31262618207667127697069147478444571725993100604132985570285945264020365521186792594046171977237619684801953364858304851239462375479244 : Int) * 925511472463 * 177532878625555439598525864302619898667075073180633360889554185090896254915383094008688340767106611884513071757092514496865 := rfl
  have hBridge22 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0) = N3.frac (-31262618207667127697069147478444571725993100604132985570285945264020365521186792594046171977237619684801953364858304851239462375479244) (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31262618207667127697069147478444571725993100604132985570285945264020365521186792594046171977237619684801953364858304851239462375479244 : Int) * (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) = (-62525236415334255394138294956889143451986201208265971140571890528040731042373585188092343954475239369603906729716609702478924750958488 : Int) * 1 * 164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) = N3.frac (-62525236415334255394138294956889143451986201208265971140571890528040731042373585188092343954475239369603906729716609702478924750958488) (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365564054264245653586918750139298725174716354473137249038276304492608967678230828821505209590763615513677234448040628508998504203719743089075429746727737103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174000155313 : Int) * (770186019897836942709404953475057888387522585071429495853153600440523503856704451659978918449542054539067673831677883839240548127535681 : Int) * (365564054264245653586918750139298725174716354473137249038276304492608967678230828821505209590763615513677234448040628508998504203719743089075429746727737103 : Int) = (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 925511472463 * 394985978176364674700933264879904831190812530124738472815518370558916164476730164905810203981321898806593285858900663260852046049997795994825281 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) = N3.frac (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153) (365564054264245653586918750139298725174716354473137249038276304492608967678230828821505209590763615513677234448040628508998504203719743089075429746727737103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925511472463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174000155313 : Int) * (-174000155313 : Int) * (856571485660630407286369 : Int) = (30276054048948122127969 : Int) * 925511472463 * 925511472463 := rfl
  have hBridge37 : (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) = N3.frac (30276054048948122127969) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P04LogY ^ 2) = (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogY) := pow_two q11EdgeS001G031082P04LogY
  have hBridge39 : (q11EdgeS001G031082P04LogY ^ 2) = N3.frac (30276054048948122127969) (856571485660630407286369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 856571485660630407286369 - (30276054048948122127969 : Int) * 1) * (856571485660630407286369 : Int) = (826295431611682285158400 : Int) * 1 * 856571485660630407286369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2)) = N3.frac (826295431611682285158400) (856571485660630407286369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (365564054264245653586918750139298725174716354473137249038276304492608967678230828821505209590763615513677234448040628508998504203719743089075429746727737103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (856571485660630407286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352642964488859492033703456408434601205643109892992125948365608185858663117734705470113076374064430215546767727029879764139427391972529913079011706981580800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (826295431611682285158400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 856571485660630407286369 * (352642964488859492033703456408434601205643109892992125948365608185858663117734705470113076374064430215546767727029879764139427391972529913079011706981580800 : Int) = (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 365564054264245653586918750139298725174716354473137249038276304492608967678230828821505209590763615513677234448040628508998504203719743089075429746727737103 * (826295431611682285158400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))) = N3.frac (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153) (352642964488859492033703456408434601205643109892992125948365608185858663117734705470113076374064430215546767727029879764139427391972529913079011706981580800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (352642964488859492033703456408434601205643109892992125948365608185858663117734705470113076374064430215546767727029879764139427391972529913079011706981580800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * (176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 : Int) = (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 1 * 352642964488859492033703456408434601205643109892992125948365608185858663117734705470113076374064430215546767727029879764139427391972529913079011706981580800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2)))) = N3.frac (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153) (176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G031082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G031082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751511317151 : Int) * 549755813888 - (375755658575 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751511317150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (375755658575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (751511317150 : Int) = (1 : Int) * 1099511627776 * (375755658575 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) / q11EdgeS001G031082P04LogDown) = N3.frac (1) (751511317150) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62525236415334255394138294956889143451986201208265971140571890528040731042373585188092343954475239369603906729716609702478924750958488 : Int) * 176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 - (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495) * (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) = (-469675611942006437398187656164361315672803096221406870286694423766651870293760546346301409271403990323029878563070621760268833677017936123021342059252784791 : Int) * 164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 * 176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) = N3.frac (-469675611942006437398187656164361315672803096221406870286694423766651870293760546346301409271403990323029878563070621760268833677017936123021342059252784791) (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-469675611942006437398187656164361315672803096221406870286694423766651870293760546346301409271403990323029878563070621760268833677017936123021342059252784791 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800) * (23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000 : Int) = (23677038652730382306836480232423801194101576725860903046894950347197600794298902652547917209612283844875987616924986778082259399804175771066361193521867862535010799431429 : Int) * 1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogK : Rat) * L2.lo)) = N3.frac (23677038652730382306836480232423801194101576725860903046894950347197600794298902652547917209612283844875987616924986778082259399804175771066361193521867862535010799431429) (23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62525236415334255394138294956889143451986201208265971140571890528040731042373585188092343954475239369603906729716609702478924750958488 : Int) * 176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 + (134012487082124936424185544930471611651094748933723987477378015917496234890093529085174832476526078643522891872929577607415028098158459825949223153 : Int) * 164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495) * (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) = (-469675610065831618248438546225763686646200533106080385214558599083359647448813257884992002078956335651664777553750135539254747173207542748802904495963660649 : Int) * 164308715907332874524070930234907471043968501996771462611831769359099434383108408805717899578625151321338748347677871755708699747328495 * 176321482244429746016851728204217300602821554946496062974182804092929331558867352735056538187032215107773383863514939882069713695986264956539505853490790400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) = N3.frac (-469675610065831618248438546225763686646200533106080385214558599083359647448813257884992002078956335651664777553750135539254747173207542748802904495963660649) (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751511317150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-469675610065831618248438546225763686646200533106080385214558599083359647448813257884992002078956335651664777553750135539254747173207542748802904495963660649 : Int) * 751511317150 + (1 : Int) * 1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800) * (112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800 : Int) = (-42697782733108114598052218323298650529987928094317805768515787935550877476201954337167857685719461803124935277923186301552697902387615747841859422405920987 : Int) * 1234250375711008222117962097429521104219750884625472440819279628650505320912071469145395767309225505754413687044604579174487995871903854695776540974435532800 * 751511317150 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) / q11EdgeS001G031082P04LogDown)) = N3.frac (-42697782733108114598052218323298650529987928094317805768515787935550877476201954337167857685719461803124935277923186301552697902387615747841859422405920987) (112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42697782733108114598052218323298650529987928094317805768515787935550877476201954337167857685719461803124935277923186301552697902387615747841859422405920987 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800) * (2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000 : Int) = (2152458062595172959606431111715835509443256304001524080287770758556013515578731043182130687314180132559309112567504137638121770937306738283320170571501935498787493763281 : Int) * 112204579610091656556178372493592827656340989511406585529025420786409574628370133558672342482656864159492153367691325379498908715627623154161503724948684800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) / q11EdgeS001G031082P04LogDown)) + ((q11EdgeS001G031082P04LogK : Rat) * L2.hi)) = N3.frac (2152458062595172959606431111715835509443256304001524080287770758556013515578731043182130687314180132559309112567504137638121770937306738283320170571501935498787493763281) (2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105843982928 : Int) * 23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000 ≤ (23677038652730382306836480232423801194101576725860903046894950347197600794298902652547917209612283844875987616924986778082259399804175771066361193521867862535010799431429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7200372607979511661426945181568672421457327040843634568038163448773504167445128544451892293146723338234873932099185235365120063642285981965009892683529872589555083771904 rfl
  have hInt115 : (23677038652730382306836480232423801194101576725860903046894950347197600794298902652547917209612283844875987616924986778082259399804175771066361193521867862535010799431429 : Int) * 1099511627776 < ((1105843982928 : Int)+1) * 23541457666607059900626413296308919987101571743497322861085503170976740282288960822017588945564756503189347973720637877931365888059689611354380435456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16341085058627548239199468114740247565644244702653688293047339722203236114843832277565696652418033164954474041621452642566245824417403629389370542772470127410444916228095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogK : Rat) * L2.lo))) = N3.frac (1105843982928) 1099511627776 := root129_rdn_cert (1105843982928 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105843984602 : Int)-1) * 2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000 < (2152458062595172959606431111715835509443256304001524080287770758556013515578731043182130687314180132559309112567504137638121770937306738283320170571501935498787493763281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274743312926570188205517675154083615148314458526102087171331527724178128640610511115833098871243944832345223467262135456842114632653613000561805310395741976540328493055 rfl
  have hInt119 : (2152458062595172959606431111715835509443256304001524080287770758556013515578731043182130687314180132559309112567504137638121770937306738283320170571501935498787493763281 : Int) * 1099511627776 ≤ (1105843984602 : Int) * 2140132515146096354602401208755356362463779249408847532825954833725158207480814620183417176869523318471758906701876170721033262550880873759489130496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865389202219526166396883533601272747315464790882745445654623306000980078840204109067584077998279373639413683234614035264191147918227260758927325185604258023459671506944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) / q11EdgeS001G031082P04LogDown)) + ((q11EdgeS001G031082P04LogK : Rat) * L2.hi))) = N3.frac (1105843984602) 1099511627776 := root129_rup_cert (1105843984602 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P04LogPositive.lo = N3.frac (69115248933) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G031082P04LogPositive.hi = N3.frac (552921992301) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105843982928 : Int) * 68719476736 = (69115248933 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogK : Rat) * L2.lo))) = q11EdgeS001G031082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105843984602 : Int) * 549755813888 = (552921992301 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P04LogY * q11EdgeS001G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P04LogY) * q11EdgeS001G031082P04LogP6) / ((1 : Rat) - (q11EdgeS001G031082P04LogY ^ 2))))) + ((q11EdgeS001G031082P04LogUp - q11EdgeS001G031082P04LogDown) / q11EdgeS001G031082P04LogDown)) + ((q11EdgeS001G031082P04LogK : Rat) * L2.hi))) = q11EdgeS001G031082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P04LogValue : QI := ⟨((69115248933 : Rat) / 68719476736), ((552921992301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082P04LogValue_exact : logI q11EdgeS001G031082P04LogArgument = q11EdgeS001G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P04LogArgument q11EdgeS001G031082P04LogK q11EdgeS001G031082P04LogPositive q11EdgeS001G031082P04LogValue q11EdgeS001G031082P04LogK_exact q11EdgeS001G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04LogArgument = N3.frac (110019379311906171077604087189664109162281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (110019379311906171077604087189664109162281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110019379311906171077604087189664109162280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P04LogPositive.lo = N3.frac (69115248933) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G031082P04LogPositive.hi = N3.frac (552921992301) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082P04LogValue.lo = N3.frac (69115248933) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G031082P04LogValue.hi = N3.frac (552921992301) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69115248933 : Int) * 68719476736 = (69115248933 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G031082P04LogPositive.lo = q11EdgeS001G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552921992301 : Int) * 549755813888 = (552921992301 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082P04LogPositive.hi = q11EdgeS001G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P04AtanMagnitude : Rat := ((330737459343210996659 : Rat) / 25141843590000000000)
def q11EdgeS001G031082P04AtanReduced : Rat := ((25141843590000000000 : Rat) / 330737459343210996659)
def q11EdgeS001G031082P04AtanRatio : Rat := ((25141843590000000000 : Rat) / 330737459343210996659)
def q11EdgeS001G031082P04AtanDown : Rat := ((41791077167 : Rat) / 549755813888)
def q11EdgeS001G031082P04AtanUp : Rat := ((83582154335 : Rat) / 1099511627776)
def q11EdgeS001G031082P04AtanIndex : Nat := 0
theorem q11EdgeS001G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P04AtanArgument = q11EdgeS001G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P04AtanArgument = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (330737459343210996659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330737459343210996659 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P04AtanMagnitude = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330737459343210996659 : Int) * 25141843590000000000 = (330737459343210996659 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P04AtanArgument = q11EdgeS001G031082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P04AtanMagnitude = q11EdgeS001G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P04AtanMagnitude = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (330737459343210996659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305595615753210996658 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (330737459343210996659 : Int) = (25141843590000000000 : Int) * 1 * (330737459343210996659 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P04AtanMagnitude) = N3.frac (25141843590000000000) (330737459343210996659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P04AtanReduced = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hInt14 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 330737459343210996659 = (25141843590000000000 : Int) * 330737459343210996659 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P04AtanMagnitude) = q11EdgeS001G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P04AtanIndex_exact : atIdx q11EdgeS001G031082P04AtanReduced = q11EdgeS001G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P04AtanReduced = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330737459343210996659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330737459343210996658 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 330737459343210996659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129602710623210996658 rfl
  have hBridge13 : q11EdgeS001G031082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P04AtanIndex]
theorem q11EdgeS001G031082P04AtanRatio_exact : (q11EdgeS001G031082P04AtanReduced - (q11EdgeS001G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P04AtanReduced * ((q11EdgeS001G031082P04AtanIndex : Rat) / 4)) = q11EdgeS001G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P04AtanReduced = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 330737459343210996659) * (330737459343210996659 : Int) = (25141843590000000000 : Int) * 330737459343210996659 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P04AtanReduced - ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (330737459343210996659) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330737459343210996659 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P04AtanReduced * ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P04AtanReduced * ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (330737459343210996659 : Int) = (25141843590000000000 : Int) * 330737459343210996659 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P04AtanReduced - ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P04AtanReduced * ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (330737459343210996659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P04AtanRatio = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hInt35 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330737459343210996659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 330737459343210996659 = (25141843590000000000 : Int) * 330737459343210996659 := rfl
  have hBridge38 : ((q11EdgeS001G031082P04AtanReduced - ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P04AtanReduced * ((q11EdgeS001G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P04AtanDown_exact : rdn q11EdgeS001G031082P04AtanRatio = q11EdgeS001G031082P04AtanDown := by
  have hBridge1 : q11EdgeS001G031082P04AtanRatio = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hInt2 : 0 < (330737459343210996659 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83582154334 : Int) * 330737459343210996659 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71179757961503629894 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((83582154334 : Int)+1) * 330737459343210996659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259557701381707366764 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P04AtanRatio) = N3.frac (83582154334) 1099511627776 := root129_rdn_cert (83582154334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83582154334 : Int) * 549755813888 = (41791077167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P04AtanRatio) = q11EdgeS001G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P04AtanUp_exact : rup q11EdgeS001G031082P04AtanRatio = q11EdgeS001G031082P04AtanUp := by
  have hBridge1 : q11EdgeS001G031082P04AtanRatio = N3.frac (25141843590000000000) (330737459343210996659) := rfl
  have hInt2 : 0 < (330737459343210996659 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83582154335 : Int)-1) * 330737459343210996659 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71179757961503629893 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (83582154335 : Int) * 330737459343210996659 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259557701381707366765 rfl
  have hBridge5 : (rup q11EdgeS001G031082P04AtanRatio) = N3.frac (83582154335) 1099511627776 := root129_rup_cert (83582154335 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P04AtanUp = N3.frac (83582154335) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83582154335 : Int) * 1099511627776 = (83582154335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P04AtanRatio) = q11EdgeS001G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P04AtanH0 : Rat := ((1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G031082P04AtanH1 : Rat := ((1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G031082P04AtanH2 : Rat := ((2721860860737205658269030821458921669678132315856155077195726981317202291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G031082P04AtanH3 : Rat := ((9002589445631453963325852319148030980162818803455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G031082P04AtanH4 : Rat := ((3308827556763226891728983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P04AtanP1 : Rat := ((1746494130778148745889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G031082P04AtanP2 : Rat := ((3050241748842521334529515733868623494400321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G031082P04AtanP3 : Rat := ((5327229311807939596675643634765062424314611351070060600269030369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G031082P04AtanP4 : Rat := ((9303974726381883001035047858475262021053356884508442860327749514524810487643404903041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G031082P04AtanP5 : Rat := ((16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G031082P04AtanP6 : Rat := ((28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G031082P04AtanH6_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 6 0 = q11EdgeS001G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P04AtanH5_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 5 1 = q11EdgeS001G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1746494130778148745889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH6)) = q11EdgeS001G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 5 0 q11EdgeS001G031082P04AtanH6 q11EdgeS001G031082P04AtanH5 q11EdgeS001G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f831c71e52464b6 : q11EdgeS001G031082P04AtanH4 = N3.frac (3308827556763226891728983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanH4_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 4 2 = q11EdgeS001G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH4 = N3.frac (3308827556763226891728983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f831c71e52464b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1746494130778148745889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1746494130778148745889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH5) = N3.frac (-1746494130778148745889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1746494130778148745889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308827556763226891728983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH5)) = N3.frac (3308827556763226891728983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308827556763226891728983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308827556763226891728983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH5)) = q11EdgeS001G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 4 1 q11EdgeS001G031082P04AtanH5 q11EdgeS001G031082P04AtanH4 q11EdgeS001G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2185950836d92e6d : q11EdgeS001G031082P04AtanH3 = N3.frac (9002589445631453963325852319148030980162818803455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanH3_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 3 3 = q11EdgeS001G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH3 = N3.frac (9002589445631453963325852319148030980162818803455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2185950836d92e6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH4 = N3.frac (3308827556763226891728983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f831c71e52464b6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1746494130778148745889 : Int) * (3308827556763226891728983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5778847907643977579921083326281457708323400887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH4) = N3.frac (-5778847907643977579921083326281457708323400887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5778847907643977579921083326281457708323400887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9002589445631453963325852319148030980162818803455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH4)) = N3.frac (9002589445631453963325852319148030980162818803455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9002589445631453963325852319148030980162818803455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9002589445631453963325852319148030980162818803455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH4)) = q11EdgeS001G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 3 2 q11EdgeS001G031082P04AtanH4 q11EdgeS001G031082P04AtanH3 q11EdgeS001G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dbd1ebd72ec2e30d : q11EdgeS001G031082P04AtanH2 = N3.frac (2721860860737205658269030821458921669678132315856155077195726981317202291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanH2_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 2 4 = q11EdgeS001G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH2 = N3.frac (2721860860737205658269030821458921669678132315856155077195726981317202291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbd1ebd72ec2e30d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH3 = N3.frac (9002589445631453963325852319148030980162818803455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2185950836d92e6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1746494130778148745889 : Int) * (9002589445631453963325852319148030980162818803455 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2246138518371520311026500000556081898501367424663599729726522261463785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH3) = N3.frac (-2246138518371520311026500000556081898501367424663599729726522261463785) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2246138518371520311026500000556081898501367424663599729726522261463785 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2721860860737205658269030821458921669678132315856155077195726981317202291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH3)) = N3.frac (2721860860737205658269030821458921669678132315856155077195726981317202291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2721860860737205658269030821458921669678132315856155077195726981317202291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2721860860737205658269030821458921669678132315856155077195726981317202291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH3)) = q11EdgeS001G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 2 3 q11EdgeS001G031082P04AtanH3 q11EdgeS001G031082P04AtanH2 q11EdgeS001G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a3cf0e385e87083 : q11EdgeS001G031082P04AtanH1 = N3.frac (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanH1_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 1 5 = q11EdgeS001G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH1 = N3.frac (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a3cf0e385e87083
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH2 = N3.frac (2721860860737205658269030821458921669678132315856155077195726981317202291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbd1ebd72ec2e30d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1746494130778148745889 : Int) * (2721860860737205658269030821458921669678132315856155077195726981317202291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4753714018072289770036658953451405768508404445596405346563304336594468402755672526043767631699 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH2) = N3.frac (-4753714018072289770036658953451405768508404445596405346563304336594468402755672526043767631699) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4753714018072289770036658953451405768508404445596405346563304336594468402755672526043767631699 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH2)) = N3.frac (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH2)) = q11EdgeS001G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 1 4 q11EdgeS001G031082P04AtanH2 q11EdgeS001G031082P04AtanH1 q11EdgeS001G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16ee48ac897d8230 : q11EdgeS001G031082P04AtanH0 = N3.frac (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanH0_exact : hsum (-q11EdgeS001G031082P04AtanDown ^ 2) 0 6 = q11EdgeS001G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge8 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (-1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P04AtanH0 = N3.frac (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16ee48ac897d8230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P04AtanH1 = N3.frac (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a3cf0e385e87083
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1746494130778148745889 : Int) * (1371956680227826786773629675101142730596515994729589950283365856955070589229297806980943514964141 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2396114289699772915890225083285773479495455328290807695648450059306669459591959791142337230304758602483623823956166349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH1) = N3.frac (-2396114289699772915890225083285773479495455328290807695648450059306669459591959791142337230304758602483623823956166349) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2396114289699772915890225083285773479495455328290807695648450059306669459591959791142337230304758602483623823956166349 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH1)) = N3.frac (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P04AtanDown ^ 2)) * q11EdgeS001G031082P04AtanH1)) = q11EdgeS001G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P04AtanDown ^ 2) 0 5 q11EdgeS001G031082P04AtanH1 q11EdgeS001G031082P04AtanH0 q11EdgeS001G031082P04AtanH1_exact hBridge33
theorem q11EdgeS001G031082P04AtanP0_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c6cb1a818ce27c0 : q11EdgeS001G031082P04AtanP1 = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP1_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP1 = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c6cb1a818ce27c0
  have hBridge2 : q11EdgeS001G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP0 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1746494130778148745889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1746494130778148745889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP0 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 0 q11EdgeS001G031082P04AtanP0 q11EdgeS001G031082P04AtanP1 q11EdgeS001G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97509c927d0cb13c : q11EdgeS001G031082P04AtanP2 = N3.frac (3050241748842521334529515733868623494400321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP2_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP2 = N3.frac (3050241748842521334529515733868623494400321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97509c927d0cb13c
  have hBridge2 : q11EdgeS001G031082P04AtanP1 = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c6cb1a818ce27c0
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1746494130778148745889 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3050241748842521334529515733868623494400321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP1 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (3050241748842521334529515733868623494400321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3050241748842521334529515733868623494400321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3050241748842521334529515733868623494400321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP1 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 1 q11EdgeS001G031082P04AtanP1 q11EdgeS001G031082P04AtanP2 q11EdgeS001G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f638daed82dd9ac : q11EdgeS001G031082P04AtanP3 = N3.frac (5327229311807939596675643634765062424314611351070060600269030369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP3_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP3 = N3.frac (5327229311807939596675643634765062424314611351070060600269030369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f638daed82dd9ac
  have hBridge2 : q11EdgeS001G031082P04AtanP2 = N3.frac (3050241748842521334529515733868623494400321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97509c927d0cb13c
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3050241748842521334529515733868623494400321 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5327229311807939596675643634765062424314611351070060600269030369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP2 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (5327229311807939596675643634765062424314611351070060600269030369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5327229311807939596675643634765062424314611351070060600269030369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5327229311807939596675643634765062424314611351070060600269030369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP2 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 2 q11EdgeS001G031082P04AtanP2 q11EdgeS001G031082P04AtanP3 q11EdgeS001G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71f5a88d5b23bbde : q11EdgeS001G031082P04AtanP4 = N3.frac (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP4_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP4 = N3.frac (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71f5a88d5b23bbde
  have hBridge2 : q11EdgeS001G031082P04AtanP3 = N3.frac (5327229311807939596675643634765062424314611351070060600269030369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f638daed82dd9ac
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5327229311807939596675643634765062424314611351070060600269030369 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP3 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP3 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 3 q11EdgeS001G031082P04AtanP3 q11EdgeS001G031082P04AtanP4 q11EdgeS001G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_081787a61affd1e7 : q11EdgeS001G031082P04AtanP5 = N3.frac (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP5_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP5 = N3.frac (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_081787a61affd1e7
  have hBridge2 : q11EdgeS001G031082P04AtanP4 = N3.frac (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71f5a88d5b23bbde
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9303974726381883001035047858475262021053356884508442860327749514524810487643404903041 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP4 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP4 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 4 q11EdgeS001G031082P04AtanP4 q11EdgeS001G031082P04AtanP5 q11EdgeS001G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b03786fc77cb567 : q11EdgeS001G031082P04AtanP6 = N3.frac (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanP6_exact : (q11EdgeS001G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P04AtanP6 = N3.frac (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b03786fc77cb567
  have hBridge2 : q11EdgeS001G031082P04AtanP5 = N3.frac (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_081787a61affd1e7
  have hBridge3 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41791077167 : Int) * (41791077167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1746494130778148745889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P04AtanDown ^ 2) = (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanDown) := pow_two q11EdgeS001G031082P04AtanDown
  have hBridge10 : (q11EdgeS001G031082P04AtanDown ^ 2) = N3.frac (1746494130778148745889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16249337252534191064771509188841866049989244517002424565436613427224185532264854067109435705673187792348449 : Int) * (1746494130778148745889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P04AtanP5 * (q11EdgeS001G031082P04AtanDown ^ 2)) = N3.frac (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P04AtanP5 * (q11EdgeS001G031082P04AtanDown ^ 2)) = q11EdgeS001G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P04AtanDown ^ 2) 5 q11EdgeS001G031082P04AtanP5 q11EdgeS001G031082P04AtanP6 q11EdgeS001G031082P04AtanP5_exact hBridge19
def q11EdgeS001G031082P04AtanSeries : QI := ⟨((204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Rat) / (6435 * 2 ^ 507)), ((204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G031082P04AtanShifted : QI := ⟨((204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Rat) / (6435 * 2 ^ 507)), ((204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G031082P04AtanPositive : QI := ⟨((76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Rat) / (122737884521484375 * 2 ^ 507)), ((76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G031082P04AtanValue : QI := ⟨((25682611151 : Rat) / 17179869184), ((821843556833 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3673577e1211d101 : q11EdgeS001G031082P04AtanSeries.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94e3d94eda425abe : q11EdgeS001G031082P04AtanSeries.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanSeries_exact : atser q11EdgeS001G031082P04AtanRatio = q11EdgeS001G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P04AtanRatio q11EdgeS001G031082P04AtanDown q11EdgeS001G031082P04AtanUp q11EdgeS001G031082P04AtanH0 q11EdgeS001G031082P04AtanP6 q11EdgeS001G031082P04AtanSeries
    q11EdgeS001G031082P04AtanDown_exact q11EdgeS001G031082P04AtanUp_exact q11EdgeS001G031082P04AtanH0_exact q11EdgeS001G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04AtanDown = N3.frac (41791077167) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P04AtanUp = N3.frac (83582154335) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P04AtanH0 = N3.frac (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16ee48ac897d8230
  have hBridge7 : q11EdgeS001G031082P04AtanP6 = N3.frac (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b03786fc77cb567
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41791077167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41791077167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (41791077167 : Int) * (1245859442012077328529109765289263911865430684760054542744953484987197796261439672378461617724449368898270350908963764531 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (52065808080362285382531236807016886217396500666497090274983251090925559110654169454883487895070118518212066007664673275521838563677 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) = N3.frac (52065808080362285382531236807016886217396500666497090274983251090925559110654169454883487895070118518212066007664673275521838563677) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41791077167 : Int) * (28379372140585693723508780253698439998187639851217076502146852450893048780249291375894609665683438615412293896213100139444276161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) = N3.frac (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat)) = N3.frac (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((52065808080362285382531236807016886217396500666497090274983251090925559110654169454883487895070118518212066007664673275521838563677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) - ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat))) = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((52065808080362285382531236807016886217396500666497090274983251090925559110654169454883487895070118518212066007664673275521838563677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1186004531078226698975382997584357343111778997167817242969361551941434479639293361387079236197920654970602809737124757003814205540809515887 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (204567024049212951624045339719954891083586489064484367575393228490056773673179276916278016755135889553918509576557377384552540845549498440235907743319163809 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) + ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat))) = N3.frac (204567024049212951624045339719954891083586489064484367575393228490056773673179276916278016755135889553918509576557377384552540845549498440235907743319163809) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83582154335 : Int) * 549755813888 - (41791077167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G031082P04AtanUp - q11EdgeS001G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((204567024049212951624045339719954891083586489064484367575393228490056773673179276916278016755135889553918509576557377384552540845549498440235907743319163809 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) + ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P04AtanUp - q11EdgeS001G031082P04AtanDown)) = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P04AtanSeries.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3673577e1211d101
  have hBridge52 : q11EdgeS001G031082P04AtanSeries.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94e3d94eda425abe
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) - ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat))) = q11EdgeS001G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanH0) + ((q11EdgeS001G031082P04AtanDown * q11EdgeS001G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P04AtanUp - q11EdgeS001G031082P04AtanDown)) = q11EdgeS001G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e82329a1d1e0c01 : q11EdgeS001G031082P04AtanShifted.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25f12ab8dfe94d08 : q11EdgeS001G031082P04AtanShifted.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanShifted_exact : atanS q11EdgeS001G031082P04AtanReduced = q11EdgeS001G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P04AtanReduced q11EdgeS001G031082P04AtanRatio q11EdgeS001G031082P04AtanIndex q11EdgeS001G031082P04AtanSeries q11EdgeS001G031082P04AtanShifted
    q11EdgeS001G031082P04AtanIndex_exact q11EdgeS001G031082P04AtanRatio_exact q11EdgeS001G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04AtanSeries.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3673577e1211d101
  have hBridge5 : q11EdgeS001G031082P04AtanSeries.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94e3d94eda425abe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P04AtanSeries.lo) = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P04AtanSeries.hi) = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P04AtanShifted.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e82329a1d1e0c01
  have hBridge17 : q11EdgeS001G031082P04AtanShifted.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f12ab8dfe94d08
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P04AtanSeries.lo) = q11EdgeS001G031082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P04AtanSeries.hi) = q11EdgeS001G031082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_74001d2588d9f5bc : q11EdgeS001G031082P04AtanPositive.lo = N3.frac (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38c0ee1c8b42f842 : q11EdgeS001G031082P04AtanPositive.hi = N3.frac (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P04AtanPositive_exact : atanP q11EdgeS001G031082P04AtanMagnitude = q11EdgeS001G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P04AtanMagnitude q11EdgeS001G031082P04AtanReduced q11EdgeS001G031082P04AtanShifted q11EdgeS001G031082P04AtanPositive
    q11EdgeS001G031082P04AtanReduced_exact q11EdgeS001G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04AtanMagnitude = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (330737459343210996659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305595615753210996658 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P04AtanShifted.lo = N3.frac (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e82329a1d1e0c01
  have hBridge24 : q11EdgeS001G031082P04AtanShifted.hi = N3.frac (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f12ab8dfe94d08
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (204567024051665155227717630980811895255183049755096211941610158343057100215560779252618982546819748168812744297555117411623616482552941765858004925441475489 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P04AtanShifted.hi) = N3.frac (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (204567024049211777479559572275522905454418880550714686914186032350986234005242854896143173854708116345474673635108956487770901092040064664172422341898435679 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P04AtanShifted.lo) = N3.frac (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P04AtanPositive.lo = N3.frac (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74001d2588d9f5bc
  have hBridge46 : q11EdgeS001G031082P04AtanPositive.hi = N3.frac (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38c0ee1c8b42f842
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P04AtanShifted.hi) = q11EdgeS001G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P04AtanShifted.lo) = q11EdgeS001G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P04AtanValue_exact : atanI q11EdgeS001G031082P04AtanArgument = q11EdgeS001G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P04AtanArgument q11EdgeS001G031082P04AtanMagnitude q11EdgeS001G031082P04AtanPositive q11EdgeS001G031082P04AtanValue
    q11EdgeS001G031082P04AtanMagnitude_exact q11EdgeS001G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04AtanArgument = N3.frac (330737459343210996659) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (330737459343210996659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330737459343210996659 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P04AtanPositive.lo = N3.frac (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74001d2588d9f5bc
  have hBridge10 : q11EdgeS001G031082P04AtanPositive.hi = N3.frac (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38c0ee1c8b42f842
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1643687113664 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35367837328063662968370132336465110095322943039404074115355334513631034360401666497040533638996375521223173926404460641569961604322475870588895803206375106028751896444928 rfl
  have hInt13 : (76878651875271878879469126093188767455192000943721205876228033528299468601356213870922314058652925689482708323872065241578587342427353149850264395726167951531166886621603 : Int) * 1099511627776 < ((1643687113664 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16058599590421866654517747788255594359057163323601594635438073576453489516219624422573340980430365814875351006117143501360490167827847626232806040147224893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P04AtanPositive.lo) = N3.frac (1643687113664) 1099511627776 := root129_rdn_cert (1643687113664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1643687113666 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35392461205349651479443438100080797903382174679548435490897828551054650587197337545268654885955946085028906123863525653434869885114213189972054454841023887170034410192895 rfl
  have hInt17 : (76878651875318673346663477109898065788898408293341954574956845642910038063928805872395605953932326391199500053049180960509078353292065302295674989386553354453812993494621 : Int) * 1099511627776 ≤ (1643687113666 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16033975713135878143444442024639906550997931683457233259895579539029873289423953374345219733470795251069618808658078489495581887036110306849647388512576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G031082P04AtanPositive.hi) = N3.frac (1643687113666) 1099511627776 := root129_rup_cert (1643687113666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P04AtanValue.lo = N3.frac (25682611151) (17179869184) := rfl
  have hBridge20 : q11EdgeS001G031082P04AtanValue.hi = N3.frac (821843556833) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643687113664 : Int) * 17179869184 = (25682611151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P04AtanPositive.lo) = q11EdgeS001G031082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643687113666 : Int) * 549755813888 = (821843556833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P04AtanPositive.hi) = q11EdgeS001G031082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P04 : EV := ⟨⟨((-695166869273 : Rat) / 1099511627776), ((-173791716973 : Rat) / 274877906944)⟩, ⟨((69115248933 : Rat) / 137438953472), ((552921992301 : Rat) / 1099511627776)⟩, ⟨((25682611151 : Rat) / 17179869184), ((821843556833 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G031082P04AtU_exact : edge q11EdgeS001G031082P04U q11EdgeS001G031082Y = q11EdgeS001G031082P04 := by
  refine q11Edge082_exact q11EdgeS001G031082P04U q11EdgeS001G031082Y q11EdgeS001G031082P04LogArgument q11EdgeS001G031082P04AtanArgument q11EdgeS001G031082P04LogValue q11EdgeS001G031082P04AtanValue q11EdgeS001G031082P04
    q11EdgeS001G031082P04LogArgument_exact q11EdgeS001G031082P04AtanArgument_exact q11EdgeS001G031082P04LogValue_exact q11EdgeS001G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P04U = N3.frac (330737459343210996659) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (330737459343210996659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330737459343210996659 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P04LogValue.lo = N3.frac (69115248933) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G031082P04LogValue.hi = N3.frac (552921992301) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69115248933 : Int) * (137438953472 : Int) = (69115248933 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) = N3.frac (69115248933) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552921992301 : Int) * (1099511627776 : Int) = (552921992301 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) = N3.frac (552921992301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P04AtanValue.lo = N3.frac (25682611151) (17179869184) := rfl
  have hBridge37 : q11EdgeS001G031082P04AtanValue.hi = N3.frac (821843556833) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69115248933 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68323704539 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68323704539) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330737459343210996659 : Int) * (-68323704539 : Int) * (27570623642728251667523829760000 : Int) = (-22597208452145073131265232135201 : Int) * 200602689021094205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (-22597208452145073131265232135201) (27570623642728251667523829760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5384887430220361653813248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (25682611151 : Int) * (5384887430220361653813248 : Int) = (1008919050845674800140625 : Int) * 40120537804218841 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.lo) = N3.frac (1008919050845674800140625) (5384887430220361653813248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5384887430220361653813248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27570623642728251667523829760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-22597208452145073131265232135201 : Int) * 5384887430220361653813248 + (1008919050845674800140625 : Int) * 27570623642728251667523829760000) * (27570623642728251667523829760000 : Int) = (-17431542911815218154545232135201 : Int) * 27570623642728251667523829760000 * 5384887430220361653813248 := rfl
  have hBridge57 : ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.lo)) = N3.frac (-17431542911815218154545232135201) (27570623642728251667523829760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552921992301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546589635475 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-546589635475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8822599565673040533607625523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330737459343210996659 : Int) * (-546589635475 : Int) * (8822599565673040533607625523200 : Int) = (-7231106693613333263194170115121 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (-7231106693613333263194170115121) (8822599565673040533607625523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (821843556833 : Int) * (172316397767051572922023936 : Int) = (32285409627100877735109375 : Int) * 40120537804218841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.hi) = N3.frac (32285409627100877735109375) (172316397767051572922023936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8822599565673040533607625523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8822599565673040533607625523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7231106693613333263194170115121 : Int) * 172316397767051572922023936 + (32285409627100877735109375 : Int) * 8822599565673040533607625523200) * (8822599565673040533607625523200 : Int) = (-5578093720705768323156570115121 : Int) * 8822599565673040533607625523200 * 172316397767051572922023936 := rfl
  have hBridge77 : ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.hi)) = N3.frac (-5578093720705768323156570115121) (8822599565673040533607625523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27570623642728251667523829760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-695166869273 : Int) * 27570623642728251667523829760000 ≤ (-17431542911815218154545232135201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2408247988807504387591345537024 rfl
  have hInt80 : (-17431542911815218154545232135201 : Int) * 1099511627776 < ((-695166869273 : Int)+1) * 27570623642728251667523829760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25162375653920747279932484222975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.lo))) = N3.frac (-695166869273) 1099511627776 := root129_rdn_cert (-695166869273 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8822599565673040533607625523200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-695166867892 : Int)-1) * 8822599565673040533607625523200 < (-5578093720705768323156570115121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2786101711428036998022985416703 rfl
  have hInt84 : (-5578093720705768323156570115121 : Int) * 1099511627776 ≤ (-695166867892 : Int) * 8822599565673040533607625523200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6036497854245003535584640106496 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.hi))) = N3.frac (-695166867892) 1099511627776 := root129_rup_cert (-695166867892 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P04.g.lo = N3.frac (-695166869273) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-695166869273 : Int) * 1099511627776 = (-695166869273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.lo))) = q11EdgeS001G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P04.g.hi = N3.frac (-173791716973) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-695166867892 : Int) * 274877906944 = (-173791716973 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P04AtanValue.hi))) = q11EdgeS001G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P04.l.lo = N3.frac (69115248933) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69115248933 : Int) * 137438953472 = (69115248933 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.lo) = q11EdgeS001G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P04.l.hi = N3.frac (552921992301) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552921992301 : Int) * 1099511627776 = (552921992301 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P04LogValue.hi) = q11EdgeS001G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P04.a.lo = N3.frac (25682611151) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25682611151 : Int) * 17179869184 = (25682611151 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS001G031082P04AtanValue.lo = q11EdgeS001G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P04.a.hi = N3.frac (821843556833) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821843556833 : Int) * 549755813888 = (821843556833 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G031082P04AtanValue.hi = q11EdgeS001G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P04_exact : edge (q11EdgeS001G031082X - pinnedEdge 4) q11EdgeS001G031082Y = q11EdgeS001G031082P04 := by
  rw [q11EdgeS001G031082P04U_exact]
  exact q11EdgeS001G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
