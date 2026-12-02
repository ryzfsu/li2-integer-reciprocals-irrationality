/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082P00U : Rat := ((10777966130560725082671 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082P00LogArgument : Rat := ((116428846949076617479075888484796399784494241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082P00AtanArgument : Rat := ((10777966130560725082671 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082P00U_exact : q11EdgeS001G018082X - pinnedEdge 0 = q11EdgeS001G018082P00U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (8 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (10777966130560725082671 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 0) = N3.frac (10777966130560725082671) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P00U = N3.frac (10777966130560725082671) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10777966130560725082671 : Int) * 5010079633781296645000 = (10777966130560725082671 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 0) = q11EdgeS001G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P00LogArgument_exact : q11EdgeS001G018082P00U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P00LogArgument := by
  have hBridge1 : q11EdgeS001G018082P00U = N3.frac (10777966130560725082671) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10777966130560725082671 : Int) * (10777966130560725082671 : Int) * (25100897936830131506501887017488256025000000 : Int) = (116164553911514128798853388484796399784494241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082P00U * q11EdgeS001G018082P00U) = N3.frac (116164553911514128798853388484796399784494241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00U ^ 2) = (q11EdgeS001G018082P00U * q11EdgeS001G018082P00U) := pow_two q11EdgeS001G018082P00U
  have hBridge8 : (q11EdgeS001G018082P00U ^ 2) = N3.frac (116164553911514128798853388484796399784494241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116164553911514128798853388484796399784494241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P00U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P00LogArgument = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 = (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P00U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P00AtanArgument_exact : q11EdgeS001G018082P00U / q11EdgeS001G018082Y = q11EdgeS001G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P00U = N3.frac (10777966130560725082671) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10777966130560725082671 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (10777966130560725082671 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P00U / q11EdgeS001G018082Y) = N3.frac (10777966130560725082671) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P00AtanArgument = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10777966130560725082671 : Int) * 514094385850000000000 = (10777966130560725082671 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P00U / q11EdgeS001G018082Y) = q11EdgeS001G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P00LogK : Int := 2
def q11EdgeS001G018082P00LogDown : Rat := ((79687681487 : Rat) / 68719476736)
def q11EdgeS001G018082P00LogUp : Rat := ((1275002903793 : Rat) / 1099511627776)
def q11EdgeS001G018082P00LogY : Rat := ((10968204751 : Rat) / 148407158223)
theorem q11EdgeS001G018082P00LogK_exact : logRed q11EdgeS001G018082P00LogArgument = q11EdgeS001G018082P00LogK := by
  have hBridge1 : q11EdgeS001G018082P00LogArgument = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-976851210409652446714665447903062347980639 : Int) * 116428846949076617479075888484796399784494241 + (4531059420863432532978211868614537430669371 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P00LogArgument.num = (116428846949076617479075888484796399784494241 : Int) ∧ q11EdgeS001G018082P00LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (-976851210409652446714665447903062347980639) (4531059420863432532978211868614537430669371) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116428846949076617479075888484796399784494241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116428846949076617479075888484796399784494241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116428846949076617479075888484796399784494241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116428846949076617479075888484796399784494241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P00LogArgument / pow2z (2 : Int)) = N3.frac (116428846949076617479075888484796399784494241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100403591747320526026007548069953024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100403591747320526026007548069953024099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116428846949076617479075888484796399784494241 : Int) * 3 ≤ (4 : Int) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52327826142052251666802526825422897046517277 rfl
  have hBridge42 : (q11EdgeS001G018082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100403591747320526026007548069953024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100403591747320526026007548069953024099999999 rfl
  have hInt45 : (2 : Int) * 100403591747320526026007548069953024100000000 ≤ (116428846949076617479075888484796399784494241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148479357352588800385212569314483151153482723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116428846949076617479075888484796399784494241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G018082P00LogDown_exact : rdn (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK) = q11EdgeS001G018082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogArgument = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116428846949076617479075888484796399784494241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK) = N3.frac (116428846949076617479075888484796399784494241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275002903792 : Int) * 100403591747320526026007548069953024100000000 ≤ (116428846949076617479075888484796399784494241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81845246034289866451812882461961139607638016 rfl
  have hInt18 : (116428846949076617479075888484796399784494241 : Int) * 1099511627776 < ((1275002903792 : Int)+1) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18558345713030659574194665607991884492361983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK)) = N3.frac (1275002903792) 1099511627776 := root129_rdn_cert (1275002903792 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P00LogDown = N3.frac (79687681487) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275002903792 : Int) * 68719476736 = (79687681487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK)) = q11EdgeS001G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P00LogUp_exact : rup (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK) = q11EdgeS001G018082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogArgument = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116428846949076617479075888484796399784494241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (116428846949076617479075888484796399784494241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK) = N3.frac (116428846949076617479075888484796399784494241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275002903793 : Int)-1) * 100403591747320526026007548069953024100000000 < (116428846949076617479075888484796399784494241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81845246034289866451812882461961139607638015 rfl
  have hInt18 : (116428846949076617479075888484796399784494241 : Int) * 1099511627776 ≤ (1275002903793 : Int) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18558345713030659574194665607991884492361984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK)) = N3.frac (1275002903793) 1099511627776 := root129_rup_cert (1275002903793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P00LogUp = N3.frac (1275002903793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275002903793 : Int) * 1099511627776 = (1275002903793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P00LogArgument / pow2z q11EdgeS001G018082P00LogK)) = q11EdgeS001G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P00LogY_exact : logCoordinate q11EdgeS001G018082P00LogDown = q11EdgeS001G018082P00LogY := by
  have hBridge1 : q11EdgeS001G018082P00LogDown = N3.frac (79687681487) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79687681487 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10968204751 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P00LogDown - (1 : Rat)) = N3.frac (10968204751) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79687681487 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148407158223 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P00LogDown + (1 : Rat)) = N3.frac (148407158223) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10968204751 : Int) * 68719476736 * (148407158223 : Int) = (10968204751 : Int) * 68719476736 * (148407158223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P00LogDown - (1 : Rat)) / (q11EdgeS001G018082P00LogDown + (1 : Rat))) = N3.frac (10968204751) (148407158223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P00LogDown = ((q11EdgeS001G018082P00LogDown - (1 : Rat)) / (q11EdgeS001G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P00LogDown = N3.frac (10968204751) (148407158223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt23 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10968204751 : Int) * 148407158223 = (10968204751 : Int) * 148407158223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P00LogDown = q11EdgeS001G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P00LogH0 : Rat := ((285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484 : Rat) / 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695)
def q11EdgeS001G018082P00LogH1 : Rat := ((4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789 : Rat) / 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455)
def q11EdgeS001G018082P00LogH2 : Rat := ((117983178473908901868776972731364160198215791948986213095750662534304 : Rat) / 587613525795849516014846615729269993930897128709087558709855587631895)
def q11EdgeS001G018082P00LogH3 : Rat := ((5358724187058997022879259843359828578548671095 : Rat) / 37351678383283072620656344932265548383231442957)
def q11EdgeS001G018082P00LogH4 : Rat := ((27039360485470094715892 : Rat) / 242271530730092121695019)
def q11EdgeS001G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P00LogP1 : Rat := ((120301515459858972001 : Rat) / 22024684611826556517729)
def q11EdgeS001G018082P00LogP2 : Rat := ((14472454621938687247596037159816501944001 : Rat) / 485086732250429514553978505613838290691317441)
def q11EdgeS001G018082P00LogP3 : Rat := ((1741058223443264417772829197653184112698377791279117928916001 : Rat) / 10683882287197263927542665740532181707834493249256137431088283411489)
def q11EdgeS001G018082P00LogP4 : Rat := ((209451942784074470830171212018547522113696474123093015990201341690875412139888001 : Rat) / 235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481)
def q11EdgeS001G018082P00LogP5 : Rat := ((25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001 : Rat) / 5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649)
def q11EdgeS001G018082P00LogP6 : Rat := ((3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001 : Rat) / 114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121)
theorem q11EdgeS001G018082P00LogH6_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 6 0 = q11EdgeS001G018082P00LogH6 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P00LogH5_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 5 1 = q11EdgeS001G018082P00LogH5 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22024684611826556517729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH6)) = q11EdgeS001G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 5 0 q11EdgeS001G018082P00LogH6 q11EdgeS001G018082P00LogH5 q11EdgeS001G018082P00LogH6_exact hBridge32
theorem q11EdgeS001G018082P00LogH4_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 4 2 = q11EdgeS001G018082P00LogH4 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH4 = N3.frac (27039360485470094715892) (242271530730092121695019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (1 : Int) * (242271530730092121695019 : Int) = (120301515459858972001 : Int) * 22024684611826556517729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH5) = N3.frac (120301515459858972001) (242271530730092121695019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242271530730092121695019 + (120301515459858972001 : Int) * 9) * (242271530730092121695019 : Int) = (27039360485470094715892 : Int) * 9 * 242271530730092121695019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH5)) = N3.frac (27039360485470094715892) (242271530730092121695019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27039360485470094715892 : Int) * 242271530730092121695019 = (27039360485470094715892 : Int) * 242271530730092121695019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH5)) = q11EdgeS001G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 4 1 q11EdgeS001G018082P00LogH5 q11EdgeS001G018082P00LogH4 q11EdgeS001G018082P00LogH5_exact hBridge32
theorem q11EdgeS001G018082P00LogH3_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 3 3 = q11EdgeS001G018082P00LogH3 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH3 = N3.frac (5358724187058997022879259843359828578548671095) (37351678383283072620656344932265548383231442957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH4 = N3.frac (27039360485470094715892) (242271530730092121695019) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242271530730092121695019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5335954054754724660093763561752221197604491851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (27039360485470094715892 : Int) * (5335954054754724660093763561752221197604491851 : Int) = (3252876043467480397928040229658197277739892 : Int) * 22024684611826556517729 * 242271530730092121695019 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH4) = N3.frac (3252876043467480397928040229658197277739892) (5335954054754724660093763561752221197604491851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5335954054754724660093763561752221197604491851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37351678383283072620656344932265548383231442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5335954054754724660093763561752221197604491851 + (3252876043467480397928040229658197277739892 : Int) * 7) * (37351678383283072620656344932265548383231442957 : Int) = (5358724187058997022879259843359828578548671095 : Int) * 7 * 5335954054754724660093763561752221197604491851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH4)) = N3.frac (5358724187058997022879259843359828578548671095) (37351678383283072620656344932265548383231442957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37351678383283072620656344932265548383231442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37351678383283072620656344932265548383231442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5358724187058997022879259843359828578548671095 : Int) * 37351678383283072620656344932265548383231442957 = (5358724187058997022879259843359828578548671095 : Int) * 37351678383283072620656344932265548383231442957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH4)) = q11EdgeS001G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 3 2 q11EdgeS001G018082P00LogH4 q11EdgeS001G018082P00LogH3 q11EdgeS001G018082P00LogH4_exact hBridge32
theorem q11EdgeS001G018082P00LogH2_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 2 4 = q11EdgeS001G018082P00LogH2 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH2 = N3.frac (117983178473908901868776972731364160198215791948986213095750662534304) (587613525795849516014846615729269993930897128709087558709855587631895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH3 = N3.frac (5358724187058997022879259843359828578548671095) (37351678383283072620656344932265548383231442957) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37351678383283072620656344932265548383231442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117522705159169903202969323145853998786179425741817511741971117526379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (5358724187058997022879259843359828578548671095 : Int) * (117522705159169903202969323145853998786179425741817511741971117526379 : Int) = (92094662947799733161529917102032282407273241433740270755909001585 : Int) * 22024684611826556517729 * 37351678383283072620656344932265548383231442957 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH3) = N3.frac (92094662947799733161529917102032282407273241433740270755909001585) (117522705159169903202969323145853998786179425741817511741971117526379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117522705159169903202969323145853998786179425741817511741971117526379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587613525795849516014846615729269993930897128709087558709855587631895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117522705159169903202969323145853998786179425741817511741971117526379 + (92094662947799733161529917102032282407273241433740270755909001585 : Int) * 5) * (587613525795849516014846615729269993930897128709087558709855587631895 : Int) = (117983178473908901868776972731364160198215791948986213095750662534304 : Int) * 5 * 117522705159169903202969323145853998786179425741817511741971117526379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH3)) = N3.frac (117983178473908901868776972731364160198215791948986213095750662534304) (587613525795849516014846615729269993930897128709087558709855587631895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587613525795849516014846615729269993930897128709087558709855587631895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587613525795849516014846615729269993930897128709087558709855587631895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117983178473908901868776972731364160198215791948986213095750662534304 : Int) * 587613525795849516014846615729269993930897128709087558709855587631895 = (117983178473908901868776972731364160198215791948986213095750662534304 : Int) * 587613525795849516014846615729269993930897128709087558709855587631895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH3)) = q11EdgeS001G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 2 3 q11EdgeS001G018082P00LogH3 q11EdgeS001G018082P00LogH2 q11EdgeS001G018082P00LogH3_exact hBridge32
theorem q11EdgeS001G018082P00LogH1_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 1 5 = q11EdgeS001G018082P00LogH1 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH1 = N3.frac (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789) (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH2 = N3.frac (117983178473908901868776972731364160198215791948986213095750662534304) (587613525795849516014846615729269993930897128709087558709855587631895) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587613525795849516014846615729269993930897128709087558709855587631895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (117983178473908901868776972731364160198215791948986213095750662534304 : Int) * (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) = (14193555169182252033222460630195362967933991907514038629556536953464334124999702838022304 : Int) * 22024684611826556517729 * 587613525795849516014846615729269993930897128709087558709855587631895 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH2) = N3.frac (14193555169182252033222460630195362967933991907514038629556536953464334124999702838022304) (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 + (14193555169182252033222460630195362967933991907514038629556536953464334124999702838022304 : Int) * 3) * (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) = (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789 : Int) * 3 * 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH2)) = N3.frac (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789) (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789 : Int) * 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 = (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789 : Int) * 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH2)) = q11EdgeS001G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 1 4 q11EdgeS001G018082P00LogH2 q11EdgeS001G018082P00LogH1 q11EdgeS001G018082P00LogH2_exact hBridge32
theorem q11EdgeS001G018082P00LogH0_exact : hsum (q11EdgeS001G018082P00LogY ^ 2) 0 6 = q11EdgeS001G018082P00LogH0 := by
  have hBridge1 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt2 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge6 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge8 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P00LogH0 = N3.frac (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484) (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P00LogH1 = N3.frac (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789) (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455) := rfl
  have hInt19 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120301515459858972001 : Int) * (4328194414934846969598644992062337034219647122609480153674631037137709606676112080402477789 : Int) * (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) = (520688347321559751008284303324145105269563505081149300889664078879515060684305990779958835627891229382775385789 : Int) * 22024684611826556517729 * 12942002579296994152696267594296425013755139392105898345135223500552735817653337132693366455 := rfl
  have hBridge23 : ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH1) = N3.frac (520688347321559751008284303324145105269563505081149300889664078879515060684305990779958835627891229382775385789) (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 + (520688347321559751008284303324145105269563505081149300889664078879515060684305990779958835627891229382775385789 : Int) * 1) * (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) = (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484 : Int) * 1 * 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH1)) = N3.frac (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484) (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484 : Int) * 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 = (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484 : Int) * 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P00LogY ^ 2) * q11EdgeS001G018082P00LogH1)) = q11EdgeS001G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 0 5 q11EdgeS001G018082P00LogH1 q11EdgeS001G018082P00LogH0 q11EdgeS001G018082P00LogH1_exact hBridge32
theorem q11EdgeS001G018082P00LogP0_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P00LogP0 := by
  have hBridge1 : q11EdgeS001G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P00LogP1_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P00LogP1 := by
  have hBridge1 : q11EdgeS001G018082P00LogP1 = N3.frac (120301515459858972001) (22024684611826556517729) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120301515459858972001 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 1 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP0 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120301515459858972001 : Int) * 22024684611826556517729 = (120301515459858972001 : Int) * 22024684611826556517729 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP0 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 0 q11EdgeS001G018082P00LogP0 q11EdgeS001G018082P00LogP1 q11EdgeS001G018082P00LogP0_exact hBridge19
theorem q11EdgeS001G018082P00LogP2_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P00LogP2 := by
  have hBridge1 : q11EdgeS001G018082P00LogP2 = N3.frac (14472454621938687247596037159816501944001) (485086732250429514553978505613838290691317441) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP1 = N3.frac (120301515459858972001) (22024684611826556517729) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (485086732250429514553978505613838290691317441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120301515459858972001 : Int) * (120301515459858972001 : Int) * (485086732250429514553978505613838290691317441 : Int) = (14472454621938687247596037159816501944001 : Int) * 22024684611826556517729 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP1 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (14472454621938687247596037159816501944001) (485086732250429514553978505613838290691317441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (485086732250429514553978505613838290691317441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (485086732250429514553978505613838290691317441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14472454621938687247596037159816501944001 : Int) * 485086732250429514553978505613838290691317441 = (14472454621938687247596037159816501944001 : Int) * 485086732250429514553978505613838290691317441 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP1 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 1 q11EdgeS001G018082P00LogP1 q11EdgeS001G018082P00LogP2 q11EdgeS001G018082P00LogP1_exact hBridge19
theorem q11EdgeS001G018082P00LogP3_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P00LogP3 := by
  have hBridge1 : q11EdgeS001G018082P00LogP3 = N3.frac (1741058223443264417772829197653184112698377791279117928916001) (10683882287197263927542665740532181707834493249256137431088283411489) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP2 = N3.frac (14472454621938687247596037159816501944001) (485086732250429514553978505613838290691317441) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (485086732250429514553978505613838290691317441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10683882287197263927542665740532181707834493249256137431088283411489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14472454621938687247596037159816501944001 : Int) * (120301515459858972001 : Int) * (10683882287197263927542665740532181707834493249256137431088283411489 : Int) = (1741058223443264417772829197653184112698377791279117928916001 : Int) * 485086732250429514553978505613838290691317441 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP2 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (1741058223443264417772829197653184112698377791279117928916001) (10683882287197263927542665740532181707834493249256137431088283411489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10683882287197263927542665740532181707834493249256137431088283411489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10683882287197263927542665740532181707834493249256137431088283411489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1741058223443264417772829197653184112698377791279117928916001 : Int) * 10683882287197263927542665740532181707834493249256137431088283411489 = (1741058223443264417772829197653184112698377791279117928916001 : Int) * 10683882287197263927542665740532181707834493249256137431088283411489 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP2 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 2 q11EdgeS001G018082P00LogP2 q11EdgeS001G018082P00LogP3 q11EdgeS001G018082P00LogP2_exact hBridge19
theorem q11EdgeS001G018082P00LogP4_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P00LogP4 := by
  have hBridge1 : q11EdgeS001G018082P00LogP4 = N3.frac (209451942784074470830171212018547522113696474123093015990201341690875412139888001) (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP3 = N3.frac (1741058223443264417772829197653184112698377791279117928916001) (10683882287197263927542665740532181707834493249256137431088283411489) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (10683882287197263927542665740532181707834493249256137431088283411489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1741058223443264417772829197653184112698377791279117928916001 : Int) * (120301515459858972001 : Int) * (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 : Int) = (209451942784074470830171212018547522113696474123093015990201341690875412139888001 : Int) * 10683882287197263927542665740532181707834493249256137431088283411489 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP3 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (209451942784074470830171212018547522113696474123093015990201341690875412139888001) (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209451942784074470830171212018547522113696474123093015990201341690875412139888001 : Int) * 235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 = (209451942784074470830171212018547522113696474123093015990201341690875412139888001 : Int) * 235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP3 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 3 q11EdgeS001G018082P00LogP3 q11EdgeS001G018082P00LogP4 q11EdgeS001G018082P00LogP3_exact hBridge19
theorem q11EdgeS001G018082P00LogP5_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P00LogP5 := by
  have hBridge1 : q11EdgeS001G018082P00LogP5 = N3.frac (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001) (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP4 = N3.frac (209451942784074470830171212018547522113696474123093015990201341690875412139888001) (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209451942784074470830171212018547522113696474123093015990201341690875412139888001 : Int) * (120301515459858972001 : Int) * (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 : Int) = (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001 : Int) * 235309137805399893685386683532662272977366170765561788093367700010049742139151584230788481 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP4 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001) (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001 : Int) * 5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 = (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001 : Int) * 5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP4 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 4 q11EdgeS001G018082P00LogP4 q11EdgeS001G018082P00LogP5 q11EdgeS001G018082P00LogP4_exact hBridge19
theorem q11EdgeS001G018082P00LogP6_exact : (q11EdgeS001G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P00LogP6 := by
  have hBridge1 : q11EdgeS001G018082P00LogP6 = N3.frac (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001) (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121) := rfl
  have hBridge2 : q11EdgeS001G018082P00LogP5 = N3.frac (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001) (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649) := rfl
  have hBridge3 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hInt4 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge8 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge10 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge9.trans hBridge8
  have hInt11 : (5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25197386132935831805989660585408069623447167751536661541924298828201617835654828599037606747134860001 : Int) * (120301515459858972001 : Int) * (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 : Int) = (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001 : Int) * 5182609546444765652687816885763053912940463328957052601931748527178647721477362750970728854693040046923325479649 * 22024684611826556517729 := rfl
  have hBridge15 : (q11EdgeS001G018082P00LogP5 * (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001) (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001 : Int) * 114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 = (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001 : Int) * 114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 := rfl
  have hBridge19 : (q11EdgeS001G018082P00LogP5 * (q11EdgeS001G018082P00LogY ^ 2)) = q11EdgeS001G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00LogY ^ 2) 5 q11EdgeS001G018082P00LogP5 q11EdgeS001G018082P00LogP6 q11EdgeS001G018082P00LogP5_exact hBridge19
def q11EdgeS001G018082P00LogPositive : QI := ⟨((1687065034849 : Rat) / 1099511627776), ((1687065034851 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P00LogPositive_exact : logPos q11EdgeS001G018082P00LogArgument q11EdgeS001G018082P00LogK = q11EdgeS001G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P00LogArgument q11EdgeS001G018082P00LogK q11EdgeS001G018082P00LogDown q11EdgeS001G018082P00LogUp q11EdgeS001G018082P00LogY q11EdgeS001G018082P00LogH0 q11EdgeS001G018082P00LogP6 q11EdgeS001G018082P00LogPositive
    q11EdgeS001G018082P00LogDown_exact q11EdgeS001G018082P00LogUp_exact q11EdgeS001G018082P00LogY_exact q11EdgeS001G018082P00LogH0_exact q11EdgeS001G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00LogDown = N3.frac (79687681487) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G018082P00LogUp = N3.frac (1275002903793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P00LogY = N3.frac (10968204751) (148407158223) := rfl
  have hBridge7 : q11EdgeS001G018082P00LogH0 = N3.frac (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484) (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695) := rfl
  have hBridge8 : q11EdgeS001G018082P00LogP6 = N3.frac (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001) (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79687681487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79687681486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148407158223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148407158222 rfl
  have hInt15 : (0 : Int) * 148407158223 ≤ (10968204751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10968204751 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G018082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10968204751 : Int) * (285564213401783670648838213020292110316995046597719042407135833073705139741939257294170045843745093810165676766484 : Int) * (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) = (3132126762149021528284806540679517983786681186136568386693117720621355646890657075807327301425252741561599868007280126365484 : Int) * 148407158223 * 285043525054462110897829928716967965211725483092637893106246168994825624681254951303390087008117202580782901380695 := rfl
  have hBridge21 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0) = N3.frac (3132126762149021528284806540679517983786681186136568386693117720621355646890657075807327301425252741561599868007280126365484) (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3132126762149021528284806540679517983786681186136568386693117720621355646890657075807327301425252741561599868007280126365484 : Int) * (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) = (6264253524298043056569613081359035967573362372273136773386235441242711293781314151614654602850505483123199736014560252730968 : Int) * 1 * 42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) = N3.frac (6264253524298043056569613081359035967573362372273136773386235441242711293781314151614654602850505483123199736014560252730968) (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16939985641643748637249704257449087480275684522018677561323916891638818635048996767116333252675073111509553554439556246392423548202692843067075983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10968204751 : Int) * (3031283737419416048249866585160622260166836561097253689692376929078158973579821782998847677879834424109939787170913832001 : Int) * (16939985641643748637249704257449087480275684522018677561323916891638818635048996767116333252675073111509553554439556246392423548202692843067075983 : Int) = (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 148407158223 * 114145340726687439531713188941176586282942671679774784021766255066921662600165593139917186356156355706823024208967210650262136097197121 := rfl
  have hBridge31 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) = N3.frac (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751) (16939985641643748637249704257449087480275684522018677561323916891638818635048996767116333252675073111509553554439556246392423548202692843067075983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148407158223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10968204751 : Int) * (10968204751 : Int) * (22024684611826556517729 : Int) = (120301515459858972001 : Int) * 148407158223 * 148407158223 := rfl
  have hBridge36 : (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) = N3.frac (120301515459858972001) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G018082P00LogY ^ 2) = (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogY) := pow_two q11EdgeS001G018082P00LogY
  have hBridge38 : (q11EdgeS001G018082P00LogY ^ 2) = N3.frac (120301515459858972001) (22024684611826556517729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 22024684611826556517729 - (120301515459858972001 : Int) * 1) * (22024684611826556517729 : Int) = (21904383096366697545728 : Int) * 1 * 22024684611826556517729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2)) = N3.frac (21904383096366697545728) (22024684611826556517729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16939985641643748637249704257449087480275684522018677561323916891638818635048996767116333252675073111509553554439556246392423548202692843067075983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22024684611826556517729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16847457372545915398346244229269545905648998405254970031406881607313924653479364152505604774277264135464660162005133836874628789996308118168928256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21904383096366697545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 22024684611826556517729 * (16847457372545915398346244229269545905648998405254970031406881607313924653479364152505604774277264135464660162005133836874628789996308118168928256 : Int) = (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 16939985641643748637249704257449087480275684522018677561323916891638818635048996767116333252675073111509553554439556246392423548202692843067075983 * (21904383096366697545728 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))) = N3.frac (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751) (16847457372545915398346244229269545905648998405254970031406881607313924653479364152505604774277264135464660162005133836874628789996308118168928256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16847457372545915398346244229269545905648998405254970031406881607313924653479364152505604774277264135464660162005133836874628789996308118168928256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * (8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 : Int) = (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 1 * 16847457372545915398346244229269545905648998405254970031406881607313924653479364152505604774277264135464660162005133836874628789996308118168928256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2)))) = N3.frac (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751) (8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G018082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G018082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G018082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275002903793 : Int) * 68719476736 - (79687681487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275002903792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79687681487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1275002903792 : Int) = (1 : Int) * 1099511627776 * (79687681487 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) / q11EdgeS001G018082P00LogDown) = N3.frac (1) (1275002903792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6264253524298043056569613081359035967573362372273136773386235441242711293781314151614654602850505483123199736014560252730968 : Int) * 8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 - (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985) * (154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680 : Int) = (22869101501497651455984288022517480359529382121009742899921392332588597826318793540204703035562911952184790555934223753048563852935504204469610349 : Int) * 42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 * 8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) = N3.frac (22869101501497651455984288022517480359529382121009742899921392332588597826318793540204703035562911952184790555934223753048563852935504204469610349) (154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G018082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22869101501497651455984288022517480359529382121009742899921392332588597826318793540204703035562911952184790555934223753048563852935504204469610349 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680) * (14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000 : Int) = (22598410328566759488782080332779241776394895553854858856716459955920678655423364514262687089548372957515932642893109333390165171967419333929562431181170738473437 : Int) * 154435025915004224484840572101637504135115818714837225287896414733710975990227504731301377097541587908426051485047060171350763908299491083215175680 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogK : Rat) * L2.lo)) = N3.frac (22598410328566759488782080332779241776394895553854858856716459955920678655423364514262687089548372957515932642893109333390165171967419333929562431181170738473437) (14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6264253524298043056569613081359035967573362372273136773386235441242711293781314151614654602850505483123199736014560252730968 : Int) * 8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 + (33247740690392675580059831914474883172078254822067399692336208361997853304351484758021252128046917537615990519971945941164984036751 : Int) * 42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985) * (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) = (68607304504496611619428807261866247660098738600178157307794604411731950461876200384477587770012118194288456828731809018102888472860040761652873657 : Int) * 42302499523199223184172818818443876197998903464170223168664036151602683350365817500284372718903386368734391984417808022704985 * 8423728686272957699173122114634772952824499202627485015703440803656962326739682076252802387138632067732330081002566918437314394998154059084464128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) = N3.frac (68607304504496611619428807261866247660098738600178157307794604411731950461876200384477587770012118194288456828731809018102888472860040761652873657) (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275002903792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((68607304504496611619428807261866247660098738600178157307794604411731950461876200384477587770012118194288456828731809018102888472860040761652873657 : Int) * 1275002903792 + (1 : Int) * 463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040) * (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) = (68607304504859987323411199775603502143373438219941913529839548844304817516441190830428917561612169897343586119606541839069926526975089433715214777 : Int) * 463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 * 1275002903792 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) / q11EdgeS001G018082P00LogDown)) = N3.frac (68607304504859987323411199775603502143373438219941913529839548844304817516441190830428917561612169897343586119606541839069926526975089433715214777) (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G018082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((68607304504859987323411199775603502143373438219941913529839548844304817516441190830428917561612169897343586119606541839069926526975089433715214777 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040) * (44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000 : Int) = (67795230985735281456724138820101821247047992257870663096532404728032349933899734951538316310803703378504163772870795295566803582945453648201964758739148673483369 : Int) * 463305077745012673454521716304912512405347456144511675863689244201132927970682514193904131292624763725278154455141180514052291724898473249645527040 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) / q11EdgeS001G018082P00LogDown)) + ((q11EdgeS001G018082P00LogK : Rat) * L2.hi)) = N3.frac (67795230985735281456724138820101821247047992257870663096532404728032349933899734951538316310803703378504163772870795295566803582945453648201964758739148673483369) (44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687065034849 : Int) * 14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000 ≤ (22598410328566759488782080332779241776394895553854858856716459955920678655423364514262687089548372957515932642893109333390165171967419333929562431181170738473437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13177371273835860173757546796356389018597061268982749918000295049918704166654960795349515116986412677478831300268456118095458753929357322593017020308705207386112 rfl
  have hInt114 : (22598410328566759488782080332779241776394895553854858856716459955920678655423364514262687089548372957515932642893109333390165171967419333929562431181170738473437 : Int) * 1099511627776 < ((1687065034849 : Int)+1) * 14728071776867315720066125116504431165229398604854319123067513917323205565474272225504052839044722357599835537438112275252415076093625171968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1550700503031455546308578320148042146632337335871569205067218867404501398819311430154537722058309680121004237169656157156956322164267849374982979691294792613887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogK : Rat) * L2.lo))) = N3.frac (1687065034849) 1099511627776 := root129_rdn_cert (1687065034849 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687065034851 : Int)-1) * 44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000 < (67795230985735281456724138820101821247047992257870663096532404728032349933899734951538316310803703378504163772870795295566803582945453648201964758739148673483369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33834093418335732741920087562435805614738517352086526155286205316842493445708756968473141709961647935965587859553945343953315526206438228268479358170177254457343 rfl
  have hInt118 : (67795230985735281456724138820101821247047992257870663096532404728032349933899734951538316310803703378504163772870795295566803582945453648201964758739148673483369 : Int) * 1099511627776 ≤ (1687065034851 : Int) * 44184215330601947160198375349513293495688195814562957369202541751969616696422816676512158517134167072799506612314336825757245228280875515904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10350121912266214418278287787077487880949678462476431213916336435127123250714059708039016807172519136833918752760391481803929702074437287635520641829822745542656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) / q11EdgeS001G018082P00LogDown)) + ((q11EdgeS001G018082P00LogK : Rat) * L2.hi))) = N3.frac (1687065034851) 1099511627776 := root129_rup_cert (1687065034851 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G018082P00LogPositive.lo = N3.frac (1687065034849) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G018082P00LogPositive.hi = N3.frac (1687065034851) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687065034849 : Int) * 1099511627776 = (1687065034849 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogK : Rat) * L2.lo))) = q11EdgeS001G018082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687065034851 : Int) * 1099511627776 = (1687065034851 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P00LogY * q11EdgeS001G018082P00LogP6) / ((1 : Rat) - (q11EdgeS001G018082P00LogY ^ 2))))) + ((q11EdgeS001G018082P00LogUp - q11EdgeS001G018082P00LogDown) / q11EdgeS001G018082P00LogDown)) + ((q11EdgeS001G018082P00LogK : Rat) * L2.hi))) = q11EdgeS001G018082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G018082P00LogValue : QI := ⟨((1687065034849 : Rat) / 1099511627776), ((1687065034851 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P00LogValue_exact : logI q11EdgeS001G018082P00LogArgument = q11EdgeS001G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P00LogArgument q11EdgeS001G018082P00LogK q11EdgeS001G018082P00LogPositive q11EdgeS001G018082P00LogValue q11EdgeS001G018082P00LogK_exact q11EdgeS001G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00LogArgument = N3.frac (116428846949076617479075888484796399784494241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (116428846949076617479075888484796399784494241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116428846949076617479075888484796399784494240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P00LogPositive.lo = N3.frac (1687065034849) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082P00LogPositive.hi = N3.frac (1687065034851) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082P00LogValue.lo = N3.frac (1687065034849) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082P00LogValue.hi = N3.frac (1687065034851) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687065034849 : Int) * 1099511627776 = (1687065034849 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082P00LogPositive.lo = q11EdgeS001G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687065034851 : Int) * 1099511627776 = (1687065034851 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082P00LogPositive.hi = q11EdgeS001G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P00AtanMagnitude : Rat := ((10777966130560725082671 : Rat) / 514094385850000000000)
def q11EdgeS001G018082P00AtanReduced : Rat := ((514094385850000000000 : Rat) / 10777966130560725082671)
def q11EdgeS001G018082P00AtanRatio : Rat := ((514094385850000000000 : Rat) / 10777966130560725082671)
def q11EdgeS001G018082P00AtanDown : Rat := ((26222607687 : Rat) / 549755813888)
def q11EdgeS001G018082P00AtanUp : Rat := ((52445215375 : Rat) / 1099511627776)
def q11EdgeS001G018082P00AtanIndex : Nat := 0
theorem q11EdgeS001G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P00AtanArgument = q11EdgeS001G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P00AtanArgument = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (10777966130560725082671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777966130560725082671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P00AtanMagnitude = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10777966130560725082671 : Int) * 514094385850000000000 = (10777966130560725082671 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P00AtanArgument = q11EdgeS001G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P00AtanMagnitude = q11EdgeS001G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P00AtanMagnitude = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (10777966130560725082671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10263871744710725082670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (10777966130560725082671 : Int) = (514094385850000000000 : Int) * 1 * (10777966130560725082671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P00AtanMagnitude) = N3.frac (514094385850000000000) (10777966130560725082671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P00AtanReduced = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hInt14 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 10777966130560725082671 = (514094385850000000000 : Int) * 10777966130560725082671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P00AtanMagnitude) = q11EdgeS001G018082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P00AtanIndex_exact : atIdx q11EdgeS001G018082P00AtanReduced = q11EdgeS001G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P00AtanReduced = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10777966130560725082671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10777966130560725082670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 10777966130560725082671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6665211043760725082670 rfl
  have hBridge13 : q11EdgeS001G018082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P00AtanIndex]
theorem q11EdgeS001G018082P00AtanRatio_exact : (q11EdgeS001G018082P00AtanReduced - (q11EdgeS001G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P00AtanReduced * ((q11EdgeS001G018082P00AtanIndex : Rat) / 4)) = q11EdgeS001G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P00AtanReduced = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 10777966130560725082671) * (10777966130560725082671 : Int) = (514094385850000000000 : Int) * 10777966130560725082671 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P00AtanReduced - ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (10777966130560725082671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10777966130560725082671 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P00AtanReduced * ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P00AtanReduced * ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (10777966130560725082671 : Int) = (514094385850000000000 : Int) * 10777966130560725082671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P00AtanReduced - ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P00AtanReduced * ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (10777966130560725082671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P00AtanRatio = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hInt35 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10777966130560725082671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 10777966130560725082671 = (514094385850000000000 : Int) * 10777966130560725082671 := rfl
  have hBridge38 : ((q11EdgeS001G018082P00AtanReduced - ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P00AtanReduced * ((q11EdgeS001G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P00AtanDown_exact : rdn q11EdgeS001G018082P00AtanRatio = q11EdgeS001G018082P00AtanDown := by
  have hBridge1 : q11EdgeS001G018082P00AtanRatio = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hInt2 : 0 < (10777966130560725082671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52445215374 : Int) * 10777966130560725082671 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5501891023315449816046 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((52445215374 : Int)+1) * 10777966130560725082671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5276075107245275266624 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P00AtanRatio) = N3.frac (52445215374) 1099511627776 := root129_rdn_cert (52445215374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52445215374 : Int) * 549755813888 = (26222607687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P00AtanRatio) = q11EdgeS001G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P00AtanUp_exact : rup q11EdgeS001G018082P00AtanRatio = q11EdgeS001G018082P00AtanUp := by
  have hBridge1 : q11EdgeS001G018082P00AtanRatio = N3.frac (514094385850000000000) (10777966130560725082671) := rfl
  have hInt2 : 0 < (10777966130560725082671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52445215375 : Int)-1) * 10777966130560725082671 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501891023315449816045 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (52445215375 : Int) * 10777966130560725082671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5276075107245275266625 rfl
  have hBridge5 : (rup q11EdgeS001G018082P00AtanRatio) = N3.frac (52445215375) 1099511627776 := root129_rup_cert (52445215375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P00AtanUp = N3.frac (52445215375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52445215375 : Int) * 1099511627776 = (52445215375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P00AtanRatio) = q11EdgeS001G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P00AtanH0 : Rat := ((970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G018082P00AtanH1 : Rat := ((3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G018082P00AtanH2 : Rat := ((2122289408351925268499861973840868990101650343086939034331829924183512493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G018082P00AtanH3 : Rat := ((1003007653218639960614807100958973427350170613415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G018082P00AtanH4 : Rat := ((3318357377555073427032263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P00AtanP1 : Rat := ((687625153906311489969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G018082P00AtanP2 : Rat := ((472828352284678563732583697363828787620961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G018082P00AtanP3 : Rat := ((325128668511019765401152370331821323585478459627401026725640209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G018082P00AtanP4 : Rat := ((223566650724244096359850921302058538144156189091736618071240274847372344194206563521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G018082P00AtanP5 : Rat := ((153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G018082P00AtanP6 : Rat := ((105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G018082P00AtanH6_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 6 0 = q11EdgeS001G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P00AtanH5_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 5 1 = q11EdgeS001G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-687625153906311489969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH6)) = q11EdgeS001G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 5 0 q11EdgeS001G018082P00AtanH6 q11EdgeS001G018082P00AtanH5 q11EdgeS001G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8837566e990052e3 : q11EdgeS001G018082P00AtanH4 = N3.frac (3318357377555073427032263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanH4_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 4 2 = q11EdgeS001G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH4 = N3.frac (3318357377555073427032263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8837566e990052e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-687625153906311489969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-687625153906311489969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH5) = N3.frac (-687625153906311489969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-687625153906311489969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318357377555073427032263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH5)) = N3.frac (3318357377555073427032263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318357377555073427032263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318357377555073427032263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH5)) = q11EdgeS001G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 4 1 q11EdgeS001G018082P00AtanH5 q11EdgeS001G018082P00AtanH4 q11EdgeS001G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26ccdd374e2457e9 : q11EdgeS001G018082P00AtanH3 = N3.frac (1003007653218639960614807100958973427350170613415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanH3_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 3 3 = q11EdgeS001G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH3 = N3.frac (1003007653218639960614807100958973427350170613415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26ccdd374e2457e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH4 = N3.frac (3318357377555073427032263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8837566e990052e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-687625153906311489969 : Int) * (3318357377555073427032263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-253531778050827950032317361924449809040429983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH4) = N3.frac (-253531778050827950032317361924449809040429983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-253531778050827950032317361924449809040429983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003007653218639960614807100958973427350170613415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH4)) = N3.frac (1003007653218639960614807100958973427350170613415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003007653218639960614807100958973427350170613415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003007653218639960614807100958973427350170613415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH4)) = q11EdgeS001G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 3 2 q11EdgeS001G018082P00AtanH4 q11EdgeS001G018082P00AtanH3 q11EdgeS001G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7365437bb0aae60 : q11EdgeS001G018082P00AtanH2 = N3.frac (2122289408351925268499861973840868990101650343086939034331829924183512493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanH2_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 2 4 = q11EdgeS001G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH2 = N3.frac (2122289408351925268499861973840868990101650343086939034331829924183512493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7365437bb0aae60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH3 = N3.frac (1003007653218639960614807100958973427350170613415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26ccdd374e2457e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-687625153906311489969 : Int) * (1003007653218639960614807100958973427350170613415 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-689693291913675606008566348090969850658244068308004931645507349334135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH3) = N3.frac (-689693291913675606008566348090969850658244068308004931645507349334135) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-689693291913675606008566348090969850658244068308004931645507349334135 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122289408351925268499861973840868990101650343086939034331829924183512493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH3)) = N3.frac (2122289408351925268499861973840868990101650343086939034331829924183512493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122289408351925268499861973840868990101650343086939034331829924183512493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122289408351925268499861973840868990101650343086939034331829924183512493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH3)) = q11EdgeS001G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 2 3 q11EdgeS001G018082P00AtanH3 q11EdgeS001G018082P00AtanH2 q11EdgeS001G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7bf3bed52960adf : q11EdgeS001G018082P00AtanH1 = N3.frac (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanH1_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 1 5 = q11EdgeS001G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH1 = N3.frac (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c7bf3bed52960adf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH2 = N3.frac (2122289408351925268499861973840868990101650343086939034331829924183512493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7365437bb0aae60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-687625153906311489969 : Int) * (2122289408351925268499861973840868990101650343086939034331829924183512493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1459339581051727366425644533045059823954166078842413980993080559495413001025595942314755682717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH2) = N3.frac (-1459339581051727366425644533045059823954166078842413980993080559495413001025595942314755682717) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1459339581051727366425644533045059823954166078842413980993080559495413001025595942314755682717 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH2)) = N3.frac (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH2)) = q11EdgeS001G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 1 4 q11EdgeS001G018082P00AtanH2 q11EdgeS001G018082P00AtanH1 q11EdgeS001G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f9066ab38b614f3 : q11EdgeS001G018082P00AtanH0 = N3.frac (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanH0_exact : hsum (-q11EdgeS001G018082P00AtanDown ^ 2) 0 6 = q11EdgeS001G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge8 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (-687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P00AtanH0 = N3.frac (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f9066ab38b614f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P00AtanH1 = N3.frac (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c7bf3bed52960adf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-687625153906311489969 : Int) * (3207946234497275996502611179194917805379861099838907587860188801335398895471714664356026059008809 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-735288174406453938902001584351838847853991073987262194292162222986002586270234104369360889948552010132280600028712307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH1) = N3.frac (-735288174406453938902001584351838847853991073987262194292162222986002586270234104369360889948552010132280600028712307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-735288174406453938902001584351838847853991073987262194292162222986002586270234104369360889948552010132280600028712307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH1)) = N3.frac (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P00AtanDown ^ 2)) * q11EdgeS001G018082P00AtanH1)) = q11EdgeS001G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P00AtanDown ^ 2) 0 5 q11EdgeS001G018082P00AtanH1 q11EdgeS001G018082P00AtanH0 q11EdgeS001G018082P00AtanH1_exact hBridge33
theorem q11EdgeS001G018082P00AtanP0_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1dfddcd070877a1 : q11EdgeS001G018082P00AtanP1 = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP1_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP1 = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1dfddcd070877a1
  have hBridge2 : q11EdgeS001G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP0 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (687625153906311489969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (687625153906311489969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP0 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 0 q11EdgeS001G018082P00AtanP0 q11EdgeS001G018082P00AtanP1 q11EdgeS001G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f067fb7a3aded56d : q11EdgeS001G018082P00AtanP2 = N3.frac (472828352284678563732583697363828787620961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP2_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP2 = N3.frac (472828352284678563732583697363828787620961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f067fb7a3aded56d
  have hBridge2 : q11EdgeS001G018082P00AtanP1 = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1dfddcd070877a1
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (687625153906311489969 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (472828352284678563732583697363828787620961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP1 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (472828352284678563732583697363828787620961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472828352284678563732583697363828787620961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (472828352284678563732583697363828787620961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP1 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 1 q11EdgeS001G018082P00AtanP1 q11EdgeS001G018082P00AtanP2 q11EdgeS001G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0cac9144b1ce02d : q11EdgeS001G018082P00AtanP3 = N3.frac (325128668511019765401152370331821323585478459627401026725640209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP3_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP3 = N3.frac (325128668511019765401152370331821323585478459627401026725640209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0cac9144b1ce02d
  have hBridge2 : q11EdgeS001G018082P00AtanP2 = N3.frac (472828352284678563732583697363828787620961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f067fb7a3aded56d
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472828352284678563732583697363828787620961 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (325128668511019765401152370331821323585478459627401026725640209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP2 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (325128668511019765401152370331821323585478459627401026725640209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325128668511019765401152370331821323585478459627401026725640209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (325128668511019765401152370331821323585478459627401026725640209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP2 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 2 q11EdgeS001G018082P00AtanP2 q11EdgeS001G018082P00AtanP3 q11EdgeS001G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c2d7f0931bb8146 : q11EdgeS001G018082P00AtanP4 = N3.frac (223566650724244096359850921302058538144156189091736618071240274847372344194206563521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP4_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP4 = N3.frac (223566650724244096359850921302058538144156189091736618071240274847372344194206563521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c2d7f0931bb8146
  have hBridge2 : q11EdgeS001G018082P00AtanP3 = N3.frac (325128668511019765401152370331821323585478459627401026725640209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0cac9144b1ce02d
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325128668511019765401152370331821323585478459627401026725640209 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (223566650724244096359850921302058538144156189091736618071240274847372344194206563521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP3 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (223566650724244096359850921302058538144156189091736618071240274847372344194206563521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223566650724244096359850921302058538144156189091736618071240274847372344194206563521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (223566650724244096359850921302058538144156189091736618071240274847372344194206563521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP3 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 3 q11EdgeS001G018082P00AtanP3 q11EdgeS001G018082P00AtanP4 q11EdgeS001G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83e9cea90f6d126f : q11EdgeS001G018082P00AtanP5 = N3.frac (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP5_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP5 = N3.frac (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83e9cea90f6d126f
  have hBridge2 : q11EdgeS001G018082P00AtanP4 = N3.frac (223566650724244096359850921302058538144156189091736618071240274847372344194206563521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c2d7f0931bb8146
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223566650724244096359850921302058538144156189091736618071240274847372344194206563521 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP4 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP4 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 4 q11EdgeS001G018082P00AtanP4 q11EdgeS001G018082P00AtanP5 q11EdgeS001G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40aaa94c8dd6419a : q11EdgeS001G018082P00AtanP6 = N3.frac (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanP6_exact : (q11EdgeS001G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P00AtanP6 = N3.frac (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40aaa94c8dd6419a
  have hBridge2 : q11EdgeS001G018082P00AtanP5 = N3.frac (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83e9cea90f6d126f
  have hBridge3 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26222607687 : Int) * (26222607687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (687625153906311489969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P00AtanDown ^ 2) = (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanDown) := pow_two q11EdgeS001G018082P00AtanDown
  have hBridge10 : (q11EdgeS001G018082P00AtanDown ^ 2) = N3.frac (687625153906311489969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153730052612576931894057912740667459182317770792390538882923878041549324309233053285907500995476752820849 : Int) * (687625153906311489969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P00AtanP5 * (q11EdgeS001G018082P00AtanDown ^ 2)) = N3.frac (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P00AtanP5 * (q11EdgeS001G018082P00AtanDown ^ 2)) = q11EdgeS001G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P00AtanDown ^ 2) 5 q11EdgeS001G018082P00AtanP5 q11EdgeS001G018082P00AtanP6 q11EdgeS001G018082P00AtanP5_exact hBridge19
def q11EdgeS001G018082P00AtanSeries : QI := ⟨((99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Rat) / (5005 * 2 ^ 507)), ((99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G018082P00AtanShifted : QI := ⟨((99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Rat) / (5005 * 2 ^ 507)), ((99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G018082P00AtanPositive : QI := ⟨((60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Rat) / (95462799072265625 * 2 ^ 507)), ((60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G018082P00AtanValue : QI := ⟨((837351665181 : Rat) / 549755813888), ((418675832591 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2494cf80072d0442 : q11EdgeS001G018082P00AtanSeries.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5183c2209372c614 : q11EdgeS001G018082P00AtanSeries.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanSeries_exact : atser q11EdgeS001G018082P00AtanRatio = q11EdgeS001G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P00AtanRatio q11EdgeS001G018082P00AtanDown q11EdgeS001G018082P00AtanUp q11EdgeS001G018082P00AtanH0 q11EdgeS001G018082P00AtanP6 q11EdgeS001G018082P00AtanSeries
    q11EdgeS001G018082P00AtanDown_exact q11EdgeS001G018082P00AtanUp_exact q11EdgeS001G018082P00AtanH0_exact q11EdgeS001G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00AtanDown = N3.frac (26222607687) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G018082P00AtanUp = N3.frac (52445215375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P00AtanH0 = N3.frac (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f9066ab38b614f3
  have hBridge7 : q11EdgeS001G018082P00AtanP6 = N3.frac (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40aaa94c8dd6419a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26222607687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26222607687 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (26222607687 : Int) * (970130144504753513851653546483186805309310784550281343703953787257628581863421035360878159630415769379343033081131233933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (25439342184680770300366631265670826137160905391620208401423987634034653900162653225971662447794953633132779838283167189587281042971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) = N3.frac (25439342184680770300366631265670826137160905391620208401423987634034653900162653225971662447794953633132779838283167189587281042971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26222607687 : Int) * (105708651087748575554239512292704375095931025266816384800801079787995263244227207382285498343076353043903361793462580917563681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) = N3.frac (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat)) = N3.frac (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((25439342184680770300366631265670826137160905391620208401423987634034653900162653225971662447794953633132779838283167189587281042971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) - ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat))) = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((25439342184680770300366631265670826137160905391620208401423987634034653900162653225971662447794953633132779838283167189587281042971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2771956486595996708851901320485800740409092265583410558095036358606584920267660926677262856479779738556986143450393980715764894702615847 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (99951402203484688055323104057128997531616040546461040376670688950207621900629945755728686367616793869149016114693420266110078580174580192647348505211140007 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) + ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat))) = N3.frac (99951402203484688055323104057128997531616040546461040376670688950207621900629945755728686367616793869149016114693420266110078580174580192647348505211140007) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52445215375 : Int) * 549755813888 - (26222607687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G018082P00AtanUp - q11EdgeS001G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((99951402203484688055323104057128997531616040546461040376670688950207621900629945755728686367616793869149016114693420266110078580174580192647348505211140007 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) + ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P00AtanUp - q11EdgeS001G018082P00AtanDown)) = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P00AtanSeries.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2494cf80072d0442
  have hBridge52 : q11EdgeS001G018082P00AtanSeries.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5183c2209372c614
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) - ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat))) = q11EdgeS001G018082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanH0) + ((q11EdgeS001G018082P00AtanDown * q11EdgeS001G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P00AtanUp - q11EdgeS001G018082P00AtanDown)) = q11EdgeS001G018082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_758b361190a78635 : q11EdgeS001G018082P00AtanShifted.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b08c0a7ec038d63 : q11EdgeS001G018082P00AtanShifted.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanShifted_exact : atanS q11EdgeS001G018082P00AtanReduced = q11EdgeS001G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P00AtanReduced q11EdgeS001G018082P00AtanRatio q11EdgeS001G018082P00AtanIndex q11EdgeS001G018082P00AtanSeries q11EdgeS001G018082P00AtanShifted
    q11EdgeS001G018082P00AtanIndex_exact q11EdgeS001G018082P00AtanRatio_exact q11EdgeS001G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00AtanSeries.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2494cf80072d0442
  have hBridge5 : q11EdgeS001G018082P00AtanSeries.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5183c2209372c614
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P00AtanSeries.lo) = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P00AtanSeries.hi) = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P00AtanShifted.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758b361190a78635
  have hBridge17 : q11EdgeS001G018082P00AtanShifted.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b08c0a7ec038d63
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P00AtanSeries.lo) = q11EdgeS001G018082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P00AtanSeries.hi) = q11EdgeS001G018082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d841302d7a981ea6 : q11EdgeS001G018082P00AtanPositive.lo = N3.frac (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1d790590721aa63 : q11EdgeS001G018082P00AtanPositive.hi = N3.frac (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P00AtanPositive_exact : atanP q11EdgeS001G018082P00AtanMagnitude = q11EdgeS001G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P00AtanMagnitude q11EdgeS001G018082P00AtanReduced q11EdgeS001G018082P00AtanShifted q11EdgeS001G018082P00AtanPositive
    q11EdgeS001G018082P00AtanReduced_exact q11EdgeS001G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00AtanMagnitude = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (10777966130560725082671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10263871744710725082670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P00AtanShifted.lo = N3.frac (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758b361190a78635
  have hBridge24 : q11EdgeS001G018082P00AtanShifted.hi = N3.frac (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b08c0a7ec038d63
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (99951402205391957524845997260017778553968921083603585994839412169207875878037780906216104205593128347400087564358329176054248520066147223686757424639604647 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P00AtanShifted.hi) = N3.frac (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (99951402203484685920916609378211531715652023772394470261669644450981492167451949628658297761517880327656616625263021577230748123371215041508379584196937817 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P00AtanShifted.lo) = N3.frac (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P00AtanPositive.lo = N3.frac (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d841302d7a981ea6
  have hBridge46 : q11EdgeS001G018082P00AtanPositive.hi = N3.frac (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1d790590721aa63
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P00AtanShifted.hi) = q11EdgeS001G018082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P00AtanShifted.lo) = q11EdgeS001G018082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P00AtanValue_exact : atanI q11EdgeS001G018082P00AtanArgument = q11EdgeS001G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P00AtanArgument q11EdgeS001G018082P00AtanMagnitude q11EdgeS001G018082P00AtanPositive q11EdgeS001G018082P00AtanValue
    q11EdgeS001G018082P00AtanMagnitude_exact q11EdgeS001G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00AtanArgument = N3.frac (10777966130560725082671) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (10777966130560725082671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777966130560725082671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P00AtanPositive.lo = N3.frac (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d841302d7a981ea6
  have hBridge10 : q11EdgeS001G018082P00AtanPositive.hi = N3.frac (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1d790590721aa63
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1674703330362 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25910774161788186486293336348671931267932442886475955439164083080634313303370240076592719508657919796672743311170735508456006762551078797785815518131891749133473697234944 rfl
  have hInt13 : (60922823572330280839372816866403261858376298930020721690162672824050223190422223593781938924165339268104437826364362501060920628670293505155588809778151377954823594108469 : Int) * 1099511627776 < ((1674703330362 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14087565663700558775952792637221949974363195395861786922564123211653649711779652860884738528673990131403887191901623269378789060232506144186619248920908250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P00AtanPositive.lo) = N3.frac (1674703330362) 1099511627776 := root129_rdn_cert (1674703330362 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1674703330364 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25910819143429876424408239447777874721780186920197211709765206176294776166780755387761925483926435946919850328010147216408829941610079823820500564365063023354471207927807 rfl
  have hInt17 : (60922823572366659158434376785322237087188385923201707738623635415605084809308383684950215562591522998305120689577589654743805238336971601958016150411742971144605201537483 : Int) * 1099511627776 ≤ (1674703330364 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14087520682058868837837889538116006520515451362140530651963000115993186848369137549715532553405473981156780175062211561425965881173505118151934202687736976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G018082P00AtanPositive.hi) = N3.frac (1674703330364) 1099511627776 := root129_rup_cert (1674703330364 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P00AtanValue.lo = N3.frac (837351665181) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G018082P00AtanValue.hi = N3.frac (418675832591) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674703330362 : Int) * 549755813888 = (837351665181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P00AtanPositive.lo) = q11EdgeS001G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674703330364 : Int) * 274877906944 = (418675832591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P00AtanPositive.hi) = q11EdgeS001G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P00 : EV := ⟨⟨((-378832022669 : Rat) / 1099511627776), ((-189416011333 : Rat) / 549755813888)⟩, ⟨((1687065034849 : Rat) / 2199023255552), ((1687065034851 : Rat) / 2199023255552)⟩, ⟨((837351665181 : Rat) / 549755813888), ((418675832591 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G018082P00AtU_exact : edge q11EdgeS001G018082P00U q11EdgeS001G018082Y = q11EdgeS001G018082P00 := by
  refine q11Edge082_exact q11EdgeS001G018082P00U q11EdgeS001G018082Y q11EdgeS001G018082P00LogArgument q11EdgeS001G018082P00AtanArgument q11EdgeS001G018082P00LogValue q11EdgeS001G018082P00AtanValue q11EdgeS001G018082P00
    q11EdgeS001G018082P00LogArgument_exact q11EdgeS001G018082P00AtanArgument_exact q11EdgeS001G018082P00LogValue_exact q11EdgeS001G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P00U = N3.frac (10777966130560725082671) (5010079633781296645000) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (5010079633781296645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010079633781296644999 rfl
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (10777966130560725082671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777966130560725082671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P00LogValue.lo = N3.frac (1687065034849) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082P00LogValue.hi = N3.frac (1687065034851) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687065034849 : Int) * (2199023255552 : Int) = (1687065034849 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) = N3.frac (1687065034849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687065034851 : Int) * (2199023255552 : Int) = (1687065034851 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) = N3.frac (1687065034851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P00AtanValue.lo = N3.frac (837351665181) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G018082P00AtanValue.hi = N3.frac (418675832591) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687065034849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511958220703 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511958220703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10777966130560725082671 : Int) * (-511958220703 : Int) * (11017281626852518864255755223040000 : Int) = (-5517868362999066605017787738737713 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5517868362999066605017787738737713) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (837351665181 : Int) * (4303625635489265181349904384 : Int) = (672621546955782850138828125 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.lo) = N3.frac (672621546955782850138828125) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5517868362999066605017787738737713 : Int) * 4303625635489265181349904384 + (672621546955782850138828125 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (-3795957202792262508662387738737713 : Int) * 11017281626852518864255755223040000 * 4303625635489265181349904384 := rfl
  have hBridge57 : ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.lo)) = N3.frac (-3795957202792262508662387738737713) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687065034851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511958220701 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511958220701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10777966130560725082671 : Int) * (-511958220701 : Int) * (11017281626852518864255755223040000 : Int) = (-5517868362977510672756666288572371 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5517868362977510672756666288572371) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (418675832591 : Int) * (2151812817744632590674952192 : Int) = (336310773478293061308359375 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.hi) = N3.frac (336310773478293061308359375) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5517868362977510672756666288572371 : Int) * 2151812817744632590674952192 + (336310773478293061308359375 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (-3795957202768650198857866288572371 : Int) * 11017281626852518864255755223040000 * 2151812817744632590674952192 := rfl
  have hBridge77 : ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.hi)) = N3.frac (-3795957202768650198857866288572371) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-378832022669 : Int) * 11017281626852518864255755223040000 ≤ (-3795957202792262508662387738737713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4398342226207153422037798944243712 rfl
  have hInt80 : (-3795957202792262508662387738737713 : Int) * 1099511627776 < ((-378832022669 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6618939400645365442217956278796287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.lo))) = N3.frac (-378832022669) 1099511627776 := root129_rdn_cert (-378832022669 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-378832022666 : Int)-1) * 11017281626852518864255755223040000 < (-3795957202768650198857866288572371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8325788161222699729529535257903103 rfl
  have hInt84 : (-3795957202768650198857866288572371 : Int) * 1099511627776 ≤ (-378832022666 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691493465629819134726219965136896 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.hi))) = N3.frac (-378832022666) 1099511627776 := root129_rup_cert (-378832022666 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P00.g.lo = N3.frac (-378832022669) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-378832022669 : Int) * 1099511627776 = (-378832022669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.lo))) = q11EdgeS001G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P00.g.hi = N3.frac (-189416011333) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-378832022666 : Int) * 549755813888 = (-189416011333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P00AtanValue.hi))) = q11EdgeS001G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P00.l.lo = N3.frac (1687065034849) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687065034849 : Int) * 2199023255552 = (1687065034849 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.lo) = q11EdgeS001G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P00.l.hi = N3.frac (1687065034851) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687065034851 : Int) * 2199023255552 = (1687065034851 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P00LogValue.hi) = q11EdgeS001G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P00.a.lo = N3.frac (837351665181) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837351665181 : Int) * 549755813888 = (837351665181 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G018082P00AtanValue.lo = q11EdgeS001G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P00.a.hi = N3.frac (418675832591) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418675832591 : Int) * 274877906944 = (418675832591 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G018082P00AtanValue.hi = q11EdgeS001G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P00_exact : edge (q11EdgeS001G018082X - pinnedEdge 0) q11EdgeS001G018082Y = q11EdgeS001G018082P00 := by
  rw [q11EdgeS001G018082P00U_exact]
  exact q11EdgeS001G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
