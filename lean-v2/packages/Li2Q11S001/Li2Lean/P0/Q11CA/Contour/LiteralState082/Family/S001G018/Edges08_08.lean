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
def q11EdgeS001G018082P08U : Rat := ((5767886496779428437671 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082P08LogArgument : Rat := ((33532807677292956217311885871082255931904241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082P08AtanArgument : Rat := ((5767886496779428437671 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082P08U_exact : q11EdgeS001G018082X - pinnedEdge 8 = q11EdgeS001G018082P08U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (40 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (5767886496779428437671 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 8) = N3.frac (5767886496779428437671) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P08U = N3.frac (5767886496779428437671) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5767886496779428437671 : Int) * 5010079633781296645000 = (5767886496779428437671 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 8) = q11EdgeS001G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P08LogArgument_exact : q11EdgeS001G018082P08U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P08LogArgument := by
  have hBridge1 : q11EdgeS001G018082P08U = N3.frac (5767886496779428437671) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5767886496779428437671 : Int) * (5767886496779428437671 : Int) * (25100897936830131506501887017488256025000000 : Int) = (33268514639730467537089385871082255931904241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082P08U * q11EdgeS001G018082P08U) = N3.frac (33268514639730467537089385871082255931904241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08U ^ 2) = (q11EdgeS001G018082P08U * q11EdgeS001G018082P08U) := pow_two q11EdgeS001G018082P08U
  have hBridge8 : (q11EdgeS001G018082P08U ^ 2) = N3.frac (33268514639730467537089385871082255931904241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33268514639730467537089385871082255931904241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P08U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P08LogArgument = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 = (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P08U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P08AtanArgument_exact : q11EdgeS001G018082P08U / q11EdgeS001G018082Y = q11EdgeS001G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P08U = N3.frac (5767886496779428437671) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5767886496779428437671 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (5767886496779428437671 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P08U / q11EdgeS001G018082Y) = N3.frac (5767886496779428437671) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P08AtanArgument = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5767886496779428437671 : Int) * 514094385850000000000 = (5767886496779428437671 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P08U / q11EdgeS001G018082Y) = q11EdgeS001G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P08LogK : Int := 1
def q11EdgeS001G018082P08LogDown : Rat := ((734430139629 : Rat) / 1099511627776)
def q11EdgeS001G018082P08LogUp : Rat := ((367215069815 : Rat) / 549755813888)
def q11EdgeS001G018082P08LogY : Rat := ((-365081488147 : Rat) / 1833941767405)
theorem q11EdgeS001G018082P08LogK_exact : logRed q11EdgeS001G018082P08LogArgument = q11EdgeS001G018082P08LogK := by
  have hBridge1 : q11EdgeS001G018082P08LogArgument = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9333596668706288992431873735118080078409361 : Int) * 33532807677292956217311885871082255931904241 + (-12468944450386268632349840224306287434355162 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P08LogArgument.num = (33532807677292956217311885871082255931904241 : Int) ∧ q11EdgeS001G018082P08LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (9333596668706288992431873735118080078409361) (-12468944450386268632349840224306287434355162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33532807677292956217311885871082255931904241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33532807677292956217311885871082255931904241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33532807677292956217311885871082255931904241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33532807677292956217311885871082255931904241 : Int) * 1 * (25100897936830131506501887017488256025000000 : Int) = (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P08LogArgument / pow2z (0 : Int)) = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt41 : (4 : Int) * 25100897936830131506501887017488256025000000 < (33532807677292956217311885871082255931904241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194831284558342625928109543293743695712722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33532807677292956217311885871082255931904241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G018082P08LogDown_exact : rdn (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK) = q11EdgeS001G018082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogArgument = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50201795873660263013003774034976512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33532807677292956217311885871082255931904241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK) = N3.frac (33532807677292956217311885871082255931904241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50201795873660263013003774034976512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734430139629 : Int) * 50201795873660263013003774034976512050000000 ≤ (33532807677292956217311885871082255931904241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41064995766465217974222431861362803817798016 rfl
  have hInt18 : (33532807677292956217311885871082255931904241 : Int) * 1099511627776 < ((734430139629 : Int)+1) * 50201795873660263013003774034976512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9136800107195045038781342173613708232201983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK)) = N3.frac (734430139629) 1099511627776 := root129_rdn_cert (734430139629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P08LogDown = N3.frac (734430139629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734430139629 : Int) * 1099511627776 = (734430139629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK)) = q11EdgeS001G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P08LogUp_exact : rup (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK) = q11EdgeS001G018082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogArgument = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50201795873660263013003774034976512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33532807677292956217311885871082255931904241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (33532807677292956217311885871082255931904241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK) = N3.frac (33532807677292956217311885871082255931904241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50201795873660263013003774034976512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734430139630 : Int)-1) * 50201795873660263013003774034976512050000000 < (33532807677292956217311885871082255931904241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41064995766465217974222431861362803817798015 rfl
  have hInt18 : (33532807677292956217311885871082255931904241 : Int) * 1099511627776 ≤ (734430139630 : Int) * 50201795873660263013003774034976512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9136800107195045038781342173613708232201984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK)) = N3.frac (734430139630) 1099511627776 := root129_rup_cert (734430139630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P08LogUp = N3.frac (367215069815) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734430139630 : Int) * 549755813888 = (367215069815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P08LogArgument / pow2z q11EdgeS001G018082P08LogK)) = q11EdgeS001G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P08LogY_exact : logCoordinate q11EdgeS001G018082P08LogDown = q11EdgeS001G018082P08LogY := by
  have hBridge1 : q11EdgeS001G018082P08LogDown = N3.frac (734430139629) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734430139629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365081488147 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P08LogDown - (1 : Rat)) = N3.frac (-365081488147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734430139629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833941767405 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P08LogDown + (1 : Rat)) = N3.frac (1833941767405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365081488147 : Int) * 1099511627776 * (1833941767405 : Int) = (-365081488147 : Int) * 1099511627776 * (1833941767405 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P08LogDown - (1 : Rat)) / (q11EdgeS001G018082P08LogDown + (1 : Rat))) = N3.frac (-365081488147) (1833941767405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P08LogDown = ((q11EdgeS001G018082P08LogDown - (1 : Rat)) / (q11EdgeS001G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P08LogDown = N3.frac (-365081488147) (1833941767405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt23 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365081488147 : Int) * 1833941767405 = (-365081488147 : Int) * 1833941767405 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P08LogDown = q11EdgeS001G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P08LogH0 : Rat := ((302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012 : Rat) / 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125)
def q11EdgeS001G018082P08LogH1 : Rat := ((30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343 : Rat) / 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125)
def q11EdgeS001G018082P08LogH2 : Rat := ((5427241645555219620235841033259801647560684194029130302695611755889976854752 : Rat) / 26366135751702553394681194373140285377456797668211084037241043510189039578125)
def q11EdgeS001G018082P08LogH3 : Rat := ((1155531988473745897670837955101463121383534427348703 : Rat) / 7839265994102693557864415575506028454541333746533125)
def q11EdgeS001G018082P08LogH4 : Rat := ((38196326905446979238216756 : Rat) / 332970898217024936922968475)
def q11EdgeS001G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P08LogP1 : Rat := ((133284492987628101493609 : Rat) / 3363342406232575120434025)
def q11EdgeS001G018082P08LogP2 : Rat := ((17764756070969084560409500483126439856667844881 : Rat) / 11312072141562328366326718002173201233104377700625)
def q11EdgeS001G018082P08LogP3 : Rat := ((2367766505968002695207485277407895713352447980206020130794559224865529 : Rat) / 38046371936078720627245590726032157831827990863219457485196310981513765625)
def q11EdgeS001G018082P08LogP4 : Rat := ((315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161 : Rat) / 127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625)
def q11EdgeS001G018082P08LogP5 : Rat := ((42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049 : Rat) / 430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625)
def q11EdgeS001G018082P08LogP6 : Rat := ((5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841 : Rat) / 1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625)
theorem q11EdgeS001G018082P08LogH6_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 6 0 = q11EdgeS001G018082P08LogH6 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P08LogH5_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 5 1 = q11EdgeS001G018082P08LogH5 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363342406232575120434025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH6)) = q11EdgeS001G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 5 0 q11EdgeS001G018082P08LogH6 q11EdgeS001G018082P08LogH5 q11EdgeS001G018082P08LogH6_exact hBridge32
theorem q11EdgeS001G018082P08LogH4_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 4 2 = q11EdgeS001G018082P08LogH4 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH4 = N3.frac (38196326905446979238216756) (332970898217024936922968475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36996766468558326324774275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (1 : Int) * (36996766468558326324774275 : Int) = (133284492987628101493609 : Int) * 3363342406232575120434025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH5) = N3.frac (133284492987628101493609) (36996766468558326324774275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36996766468558326324774275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332970898217024936922968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36996766468558326324774275 + (133284492987628101493609 : Int) * 9) * (332970898217024936922968475 : Int) = (38196326905446979238216756 : Int) * 9 * 36996766468558326324774275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH5)) = N3.frac (38196326905446979238216756) (332970898217024936922968475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332970898217024936922968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332970898217024936922968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38196326905446979238216756 : Int) * 332970898217024936922968475 = (38196326905446979238216756 : Int) * 332970898217024936922968475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH5)) = q11EdgeS001G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 4 1 q11EdgeS001G018082P08LogH5 q11EdgeS001G018082P08LogH4 q11EdgeS001G018082P08LogH5_exact hBridge32
theorem q11EdgeS001G018082P08LogH3_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 3 3 = q11EdgeS001G018082P08LogH3 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH3 = N3.frac (1155531988473745897670837955101463121383534427348703) (7839265994102693557864415575506028454541333746533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH4 = N3.frac (38196326905446979238216756) (332970898217024936922968475) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332970898217024936922968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119895142014670508266345082215146922077333392361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (38196326905446979238216756 : Int) * (1119895142014670508266345082215146922077333392361875 : Int) = (5090978065582198486356124698045171329457290712404 : Int) * 3363342406232575120434025 * 332970898217024936922968475 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH4) = N3.frac (5090978065582198486356124698045171329457290712404) (1119895142014670508266345082215146922077333392361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119895142014670508266345082215146922077333392361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7839265994102693557864415575506028454541333746533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119895142014670508266345082215146922077333392361875 + (5090978065582198486356124698045171329457290712404 : Int) * 7) * (7839265994102693557864415575506028454541333746533125 : Int) = (1155531988473745897670837955101463121383534427348703 : Int) * 7 * 1119895142014670508266345082215146922077333392361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH4)) = N3.frac (1155531988473745897670837955101463121383534427348703) (7839265994102693557864415575506028454541333746533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7839265994102693557864415575506028454541333746533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7839265994102693557864415575506028454541333746533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1155531988473745897670837955101463121383534427348703 : Int) * 7839265994102693557864415575506028454541333746533125 = (1155531988473745897670837955101463121383534427348703 : Int) * 7839265994102693557864415575506028454541333746533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH4)) = q11EdgeS001G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 3 2 q11EdgeS001G018082P08LogH4 q11EdgeS001G018082P08LogH3 q11EdgeS001G018082P08LogH4_exact hBridge32
theorem q11EdgeS001G018082P08LogH2_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 2 4 = q11EdgeS001G018082P08LogH2 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH2 = N3.frac (5427241645555219620235841033259801647560684194029130302695611755889976854752) (26366135751702553394681194373140285377456797668211084037241043510189039578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH3 = N3.frac (1155531988473745897670837955101463121383534427348703) (7839265994102693557864415575506028454541333746533125) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7839265994102693557864415575506028454541333746533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (1155531988473745897670837955101463121383534427348703 : Int) * (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) = (154014495214708941299602158631744572069324660386913495247403053852168939127 : Int) * 3363342406232575120434025 * 7839265994102693557864415575506028454541333746533125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH3) = N3.frac (154014495214708941299602158631744572069324660386913495247403053852168939127) (26366135751702553394681194373140285377456797668211084037241043510189039578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26366135751702553394681194373140285377456797668211084037241043510189039578125 + (154014495214708941299602158631744572069324660386913495247403053852168939127 : Int) * 5) * (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) = (5427241645555219620235841033259801647560684194029130302695611755889976854752 : Int) * 5 * 26366135751702553394681194373140285377456797668211084037241043510189039578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH3)) = N3.frac (5427241645555219620235841033259801647560684194029130302695611755889976854752) (26366135751702553394681194373140285377456797668211084037241043510189039578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5427241645555219620235841033259801647560684194029130302695611755889976854752 : Int) * 26366135751702553394681194373140285377456797668211084037241043510189039578125 = (5427241645555219620235841033259801647560684194029130302695611755889976854752 : Int) * 26366135751702553394681194373140285377456797668211084037241043510189039578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH3)) = q11EdgeS001G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 2 3 q11EdgeS001G018082P08LogH3 q11EdgeS001G018082P08LogH2 q11EdgeS001G018082P08LogH3_exact hBridge32
theorem q11EdgeS001G018082P08LogH1_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 1 5 = q11EdgeS001G018082P08LogH1 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH1 = N3.frac (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343) (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH2 = N3.frac (5427241645555219620235841033259801647560684194029130302695611755889976854752) (26366135751702553394681194373140285377456797668211084037241043510189039578125) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26366135751702553394681194373140285377456797668211084037241043510189039578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (5427241645555219620235841033259801647560684194029130302695611755889976854752 : Int) * (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) = (723367151049167867778318957903119019957137829376969309857078107376370772063549735189766171249279968 : Int) * 3363342406232575120434025 * 26366135751702553394681194373140285377456797668211084037241043510189039578125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH2) = N3.frac (723367151049167867778318957903119019957137829376969309857078107376370772063549735189766171249279968) (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 + (723367151049167867778318957903119019957137829376969309857078107376370772063549735189766171249279968 : Int) * 3) * (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) = (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343 : Int) * 3 * 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH2)) = N3.frac (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343) (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343 : Int) * 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 = (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343 : Int) * 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH2)) = q11EdgeS001G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 1 4 q11EdgeS001G018082P08LogH2 q11EdgeS001G018082P08LogH1 q11EdgeS001G018082P08LogH2_exact hBridge32
theorem q11EdgeS001G018082P08LogH0_exact : hsum (q11EdgeS001G018082P08LogY ^ 2) 0 6 = q11EdgeS001G018082P08LogH0 := by
  have hBridge1 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt2 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge6 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge8 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P08LogH0 = N3.frac (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012) (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P08LogH1 = N3.frac (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343) (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125) := rfl
  have hInt19 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133284492987628101493609 : Int) * (30282814638444498443992515463109251045672169851628545801568106288958579372760597562132089222214514343 : Int) * (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) = (4036229595323397374552144318308394603607310688211389778377284385812595961636625274449089452404267250978215000102436853333887 : Int) * 3363342406232575120434025 * 88678342462185991728642589515618396077145096066754729475133084544746625802091143480826969152895703125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH1) = N3.frac (4036229595323397374552144318308394603607310688211389778377284385812595961636625274449089452404267250978215000102436853333887) (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 + (4036229595323397374552144318308394603607310688211389778377284385812595961636625274449089452404267250978215000102436853333887 : Int) * 1) * (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) = (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012 : Int) * 1 * 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH1)) = N3.frac (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012) (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012 : Int) * 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 = (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012 : Int) * 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P08LogY ^ 2) * q11EdgeS001G018082P08LogH1)) = q11EdgeS001G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 0 5 q11EdgeS001G018082P08LogH1 q11EdgeS001G018082P08LogH0 q11EdgeS001G018082P08LogH1_exact hBridge32
theorem q11EdgeS001G018082P08LogP0_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P08LogP0 := by
  have hBridge1 : q11EdgeS001G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P08LogP1_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P08LogP1 := by
  have hBridge1 : q11EdgeS001G018082P08LogP1 = N3.frac (133284492987628101493609) (3363342406232575120434025) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133284492987628101493609 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP0 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133284492987628101493609 : Int) * 3363342406232575120434025 = (133284492987628101493609 : Int) * 3363342406232575120434025 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP0 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 0 q11EdgeS001G018082P08LogP0 q11EdgeS001G018082P08LogP1 q11EdgeS001G018082P08LogP0_exact hBridge19
theorem q11EdgeS001G018082P08LogP2_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P08LogP2 := by
  have hBridge1 : q11EdgeS001G018082P08LogP2 = N3.frac (17764756070969084560409500483126439856667844881) (11312072141562328366326718002173201233104377700625) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP1 = N3.frac (133284492987628101493609) (3363342406232575120434025) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11312072141562328366326718002173201233104377700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133284492987628101493609 : Int) * (133284492987628101493609 : Int) * (11312072141562328366326718002173201233104377700625 : Int) = (17764756070969084560409500483126439856667844881 : Int) * 3363342406232575120434025 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP1 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (17764756070969084560409500483126439856667844881) (11312072141562328366326718002173201233104377700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11312072141562328366326718002173201233104377700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11312072141562328366326718002173201233104377700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17764756070969084560409500483126439856667844881 : Int) * 11312072141562328366326718002173201233104377700625 = (17764756070969084560409500483126439856667844881 : Int) * 11312072141562328366326718002173201233104377700625 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP1 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 1 q11EdgeS001G018082P08LogP1 q11EdgeS001G018082P08LogP2 q11EdgeS001G018082P08LogP1_exact hBridge19
theorem q11EdgeS001G018082P08LogP3_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P08LogP3 := by
  have hBridge1 : q11EdgeS001G018082P08LogP3 = N3.frac (2367766505968002695207485277407895713352447980206020130794559224865529) (38046371936078720627245590726032157831827990863219457485196310981513765625) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP2 = N3.frac (17764756070969084560409500483126439856667844881) (11312072141562328366326718002173201233104377700625) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (11312072141562328366326718002173201233104377700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38046371936078720627245590726032157831827990863219457485196310981513765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17764756070969084560409500483126439856667844881 : Int) * (133284492987628101493609 : Int) * (38046371936078720627245590726032157831827990863219457485196310981513765625 : Int) = (2367766505968002695207485277407895713352447980206020130794559224865529 : Int) * 11312072141562328366326718002173201233104377700625 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP2 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (2367766505968002695207485277407895713352447980206020130794559224865529) (38046371936078720627245590726032157831827990863219457485196310981513765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38046371936078720627245590726032157831827990863219457485196310981513765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38046371936078720627245590726032157831827990863219457485196310981513765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2367766505968002695207485277407895713352447980206020130794559224865529 : Int) * 38046371936078720627245590726032157831827990863219457485196310981513765625 = (2367766505968002695207485277407895713352447980206020130794559224865529 : Int) * 38046371936078720627245590726032157831827990863219457485196310981513765625 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP2 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 2 q11EdgeS001G018082P08LogP2 q11EdgeS001G018082P08LogP3 q11EdgeS001G018082P08LogP2_exact hBridge19
theorem q11EdgeS001G018082P08LogP4_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P08LogP4 := by
  have hBridge1 : q11EdgeS001G018082P08LogP4 = N3.frac (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161) (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP3 = N3.frac (2367766505968002695207485277407895713352447980206020130794559224865529) (38046371936078720627245590726032157831827990863219457485196310981513765625) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (38046371936078720627245590726032157831827990863219457485196310981513765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2367766505968002695207485277407895713352447980206020130794559224865529 : Int) * (133284492987628101493609 : Int) * (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 : Int) = (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161 : Int) * 38046371936078720627245590726032157831827990863219457485196310981513765625 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP3 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161) (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161 : Int) * 127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 = (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161 : Int) * 127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP3 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 3 q11EdgeS001G018082P08LogP3 q11EdgeS001G018082P08LogP4 q11EdgeS001G018082P08LogP3_exact hBridge19
theorem q11EdgeS001G018082P08LogP5_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P08LogP5 := by
  have hBridge1 : q11EdgeS001G018082P08LogP5 = N3.frac (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049) (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP4 = N3.frac (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161) (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315586558261032946554695035671800784833648492078537986039072128256031340203613971057077904161 : Int) * (133284492987628101493609 : Int) * (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 : Int) = (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049 : Int) * 127962976135910521974953231624268969808290181914508989141606182604251985284402804445637762125390625 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP4 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049) (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049 : Int) * 430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 = (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049 : Int) * 430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP4 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 4 q11EdgeS001G018082P08LogP4 q11EdgeS001G018082P08LogP5 q11EdgeS001G018082P08LogP4_exact hBridge19
theorem q11EdgeS001G018082P08LogP6_exact : (q11EdgeS001G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P08LogP6 := by
  have hBridge1 : q11EdgeS001G018082P08LogP6 = N3.frac (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841) (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625) := rfl
  have hBridge2 : q11EdgeS001G018082P08LogP5 = N3.frac (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049) (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625) := rfl
  have hBridge3 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hInt4 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge8 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge10 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge9.trans hBridge8
  have hInt11 : (430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42062794411532333069051874785356008762338474011741734305913233300492357697410893174556924839260072947101595456007049 : Int) * (133284492987628101493609 : Int) * (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 : Int) = (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841 : Int) * 430383304065634882565860730463620034045737286107685155522789517000792736940831363969907491356610641579705859362722666015625 * 3363342406232575120434025 := rfl
  have hBridge15 : (q11EdgeS001G018082P08LogP5 * (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841) (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841 : Int) * 1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 = (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841 : Int) * 1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 := rfl
  have hBridge19 : (q11EdgeS001G018082P08LogP5 * (q11EdgeS001G018082P08LogY ^ 2)) = q11EdgeS001G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08LogY ^ 2) 5 q11EdgeS001G018082P08LogP5 q11EdgeS001G018082P08LogP6 q11EdgeS001G018082P08LogP5_exact hBridge19
def q11EdgeS001G018082P08LogPositive : QI := ⟨((318441296387 : Rat) / 1099511627776), ((19902581245 : Rat) / 68719476736)⟩
theorem q11EdgeS001G018082P08LogPositive_exact : logPos q11EdgeS001G018082P08LogArgument q11EdgeS001G018082P08LogK = q11EdgeS001G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P08LogArgument q11EdgeS001G018082P08LogK q11EdgeS001G018082P08LogDown q11EdgeS001G018082P08LogUp q11EdgeS001G018082P08LogY q11EdgeS001G018082P08LogH0 q11EdgeS001G018082P08LogP6 q11EdgeS001G018082P08LogPositive
    q11EdgeS001G018082P08LogDown_exact q11EdgeS001G018082P08LogUp_exact q11EdgeS001G018082P08LogY_exact q11EdgeS001G018082P08LogH0_exact q11EdgeS001G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08LogDown = N3.frac (734430139629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P08LogUp = N3.frac (367215069815) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P08LogY = N3.frac (-365081488147) (1833941767405) := rfl
  have hBridge7 : q11EdgeS001G018082P08LogH0 = N3.frac (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012) (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125) := rfl
  have hBridge8 : q11EdgeS001G018082P08LogP6 = N3.frac (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841) (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734430139629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734430139628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833941767405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833941767404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365081488147 : Int) * 1 < (0 : Int) * 1833941767405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365081488146 rfl
  have hBridge16 : q11EdgeS001G018082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P08LogY) = N3.frac (365081488147) (1833941767405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365081488147) (1833941767405))
  have hInt18 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365081488147 : Int) * (302291859312808370992693630529597078197303249960837202555670419667361962661632760505594980962535441865714375538469244402162012 : Int) * (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) = (-110361161852643640859851458297793493036574598577941965379024628425428522054211537226190263769456573570565210358835166192731956685151671764 : Int) * 1833941767405 * 298255629717484973618141486211288683593695939272625812777293135281549366699996135231145891510131174614736160538366807548828125 := rfl
  have hBridge22 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0) = N3.frac (-110361161852643640859851458297793493036574598577941965379024628425428522054211537226190263769456573570565210358835166192731956685151671764) (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110361161852643640859851458297793493036574598577941965379024628425428522054211537226190263769456573570565210358835166192731956685151671764 : Int) * (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) = (-220722323705287281719702916595586986073149197155883930758049256850857044108423074452380527538913147141130420717670332385463913370303343528 : Int) * 1 * 546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) = N3.frac (-220722323705287281719702916595586986073149197155883930758049256850857044108423074452380527538913147141130420717670332385463913370303343528) (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2654679156472514141965792926295335331985460084807969256179644273356225953266051384563407621112992989637311315684618453374924985424023806325799511863331298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365081488147 : Int) * (5606318226783923742861044548183053025668396644522700628786090469991072649924455385966472285645771243035404225593155396016450277928132449841 : Int) * (2654679156472514141965792926295335331985460084807969256179644273356225953266051384563407621112992989637311315684618453374924985424023806325799511863331298828125 : Int) = (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 1833941767405 * 1447526417498438456622448116894457447973703746493396286148173415511843632046880970340221728602576283194093327496047291745346804278959611367431640625 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) = N3.frac (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627) (2654679156472514141965792926295335331985460084807969256179644273356225953266051384563407621112992989637311315684618453374924985424023806325799511863331298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833941767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365081488147 : Int) * (-365081488147 : Int) * (3363342406232575120434025 : Int) = (133284492987628101493609 : Int) * 1833941767405 * 1833941767405 := rfl
  have hBridge37 : (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) = N3.frac (133284492987628101493609) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P08LogY ^ 2) = (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogY) := pow_two q11EdgeS001G018082P08LogY
  have hBridge39 : (q11EdgeS001G018082P08LogY ^ 2) = N3.frac (133284492987628101493609) (3363342406232575120434025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3363342406232575120434025 - (133284492987628101493609 : Int) * 1) * (3363342406232575120434025 : Int) = (3230057913244947018940416 : Int) * 1 * 3363342406232575120434025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2)) = N3.frac (3230057913244947018940416) (3363342406232575120434025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2654679156472514141965792926295335331985460084807969256179644273356225953266051384563407621112992989637311315684618453374924985424023806325799511863331298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3363342406232575120434025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2549477983746362596115796660965841962687657436560637742988534872496043867930301731755552501273653889788342754280194257204519522507394244043756221235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3230057913244947018940416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 3363342406232575120434025 * (2549477983746362596115796660965841962687657436560637742988534872496043867930301731755552501273653889788342754280194257204519522507394244043756221235200000000000 : Int) = (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 2654679156472514141965792926295335331985460084807969256179644273356225953266051384563407621112992989637311315684618453374924985424023806325799511863331298828125 * (3230057913244947018940416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))) = N3.frac (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627) (2549477983746362596115796660965841962687657436560637742988534872496043867930301731755552501273653889788342754280194257204519522507394244043756221235200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2549477983746362596115796660965841962687657436560637742988534872496043867930301731755552501273653889788342754280194257204519522507394244043756221235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * (1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 : Int) = (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 1 * 2549477983746362596115796660965841962687657436560637742988534872496043867930301731755552501273653889788342754280194257204519522507394244043756221235200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2)))) = N3.frac (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627) (1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G018082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G018082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G018082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367215069815 : Int) * 1099511627776 - (734430139629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734430139629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734430139629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734430139629 : Int) = (1 : Int) * 1099511627776 * (734430139629 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) / q11EdgeS001G018082P08LogDown) = N3.frac (1) (734430139629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220722323705287281719702916595586986073149197155883930758049256850857044108423074452380527538913147141130420717670332385463913370303343528 : Int) * 1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 - (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625) * (58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000 : Int) = (-23764863038362981973615149894272917266721638697060875447169691806814673771391984910238483516194622491018086670599198475922545376959748761927943378702004132340689 : Int) * 546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 * 1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) = N3.frac (-23764863038362981973615149894272917266721638697060875447169691806814673771391984910238483516194622491018086670599198475922545376959748761927943378702004132340689) (58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23764863038362981973615149894272917266721638697060875447169691806814673771391984910238483516194622491018086670599198475922545376959748761927943378702004132340689 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000) * (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Int) = (832842444577129131985865058620189009337927856911752206221481751715786180474191483868427489214495441001469561495711344172200697689327411230159504940702552363681688741523 : Int) * 58892941424540975970274902868310949338084886784550731863035155554658613349189970003553262779421404854110717623872487341424400969920807037410768710533120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogK : Rat) * L2.lo)) = N3.frac (832842444577129131985865058620189009337927856911752206221481751715786180474191483868427489214495441001469561495711344172200697689327411230159504940702552363681688741523) (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220722323705287281719702916595586986073149197155883930758049256850857044108423074452380527538913147141130420717670332385463913370303343528 : Int) * 1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 + (2046763001259925113859476311085530243576829236329808902080598534918515448839210939437148961891390632304903384087241275755108783158434342704473113534627 : Int) * 546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625) * (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) = (-118824314246210403285990346868286530612093220952809270051476746272836845724605787187476963561010292061267961228130628931307257485938485990443050564043442208705771 : Int) * 546983456702575633348784194793684205652498557785810933220013604170018407852549364652477084479494350836337904215496239348285347399072265625 * 1274738991873181298057898330482920981343828718280318871494267436248021933965150865877776250636826944894171377140097128602259761253697122021878110617600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) = N3.frac (-118824314246210403285990346868286530612093220952809270051476746272836845724605787187476963561010292061267961228130628931307257485938485990443050564043442208705771) (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734430139629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118824314246210403285990346868286530612093220952809270051476746272836845724605787187476963561010292061267961228130628931307257485938485990443050564043442208705771 : Int) * 734430139629 + (1 : Int) * 294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000) * (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) = (-118824314245809460172093285433543146705447790829181883231828366687809569197231226200094403285996665610796902895209656720617425057665526174634194834277042208705771 : Int) * 294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 * 734430139629 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) / q11EdgeS001G018082P08LogDown)) = N3.frac (-118824314245809460172093285433543146705447790829181883231828366687809569197231226200094403285996665610796902895209656720617425057665526174634194834277042208705771) (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118824314245809460172093285433543146705447790829181883231828366687809569197231226200094403285996665610796902895209656720617425057665526174634194834277042208705771 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000) * (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Int) = (832842453815463601676069440895034170548980368342065182302639142147295490230479317158186350168815721219353319031682464125968816978903388492978294629009021974860671588717 : Int) * 294464707122704879851374514341554746690424433922753659315175777773293066745949850017766313897107024270553588119362436707122004849604035187053843552665600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) / q11EdgeS001G018082P08LogDown)) + ((q11EdgeS001G018082P08LogK : Rat) * L2.hi)) = N3.frac (832842453815463601676069440895034170548980368342065182302639142147295490230479317158186350168815721219353319031682464125968816978903388492978294629009021974860671588717) (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318441296387 : Int) * 2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 ≤ (832842444577129131985865058620189009337927856911752206221481751715786180474191483868427489214495441001469561495711344172200697689327411230159504940702552363681688741523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242954348904451398281916072522163242053155166738356917582221936681585386612257405698170075066948554162844905375998449687979405384620837232722887101529932516526651342848 rfl
  have hInt115 : (832842444577129131985865058620189009337927856911752206221481751715786180474191483868427489214495441001469561495711344172200697689327411230159504940702552363681688741523 : Int) * 1099511627776 < ((318441296387 : Int)+1) * 2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632677556590713444016663169094582331095520945788534286667541518135729718328659098381579084084487229729279978602150346280008923224793568890849803842470067483473348657151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogK : Rat) * L2.lo))) = N3.frac (318441296387) 1099511627776 := root129_rdn_cert (318441296387 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318441299920 : Int)-1) * 2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 < (832842453815463601676069440895034170548980368342065182302639142147295490230479317158186350168815721219353319031682464125968816978903388492978294629009021974860671588717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167234848188583196843599703698281205885392041886939342818867732558868166902051274428480034209582041504667667847789795689030226000790821082028547832811169314784665403391 rfl
  have hInt119 : (832842453815463601676069440895034170548980368342065182302639142147295490230479317158186350168815721219353319031682464125968816978903388492978294629009021974860671588717 : Int) * 1099511627776 ≤ (318441299920 : Int) * 2875631905495164842298579241616745573148676112526891204249763454817315104940916504079749159151435783892124883978148795967988328609414406123572690944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1708397057306581645454979537918464367263284070639951861430895722258446938038865229651269124941853742387457216130359000278958102608623585041544143111188830685215334596608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) / q11EdgeS001G018082P08LogDown)) + ((q11EdgeS001G018082P08LogK : Rat) * L2.hi))) = N3.frac (318441299920) 1099511627776 := root129_rup_cert (318441299920 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P08LogPositive.lo = N3.frac (318441296387) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G018082P08LogPositive.hi = N3.frac (19902581245) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318441296387 : Int) * 1099511627776 = (318441296387 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogK : Rat) * L2.lo))) = q11EdgeS001G018082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318441299920 : Int) * 68719476736 = (19902581245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P08LogY * q11EdgeS001G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P08LogY) * q11EdgeS001G018082P08LogP6) / ((1 : Rat) - (q11EdgeS001G018082P08LogY ^ 2))))) + ((q11EdgeS001G018082P08LogUp - q11EdgeS001G018082P08LogDown) / q11EdgeS001G018082P08LogDown)) + ((q11EdgeS001G018082P08LogK : Rat) * L2.hi))) = q11EdgeS001G018082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P08LogValue : QI := ⟨((318441296387 : Rat) / 1099511627776), ((19902581245 : Rat) / 68719476736)⟩
theorem q11EdgeS001G018082P08LogValue_exact : logI q11EdgeS001G018082P08LogArgument = q11EdgeS001G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P08LogArgument q11EdgeS001G018082P08LogK q11EdgeS001G018082P08LogPositive q11EdgeS001G018082P08LogValue q11EdgeS001G018082P08LogK_exact q11EdgeS001G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08LogArgument = N3.frac (33532807677292956217311885871082255931904241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (33532807677292956217311885871082255931904241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33532807677292956217311885871082255931904240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P08LogPositive.lo = N3.frac (318441296387) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082P08LogPositive.hi = N3.frac (19902581245) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G018082P08LogValue.lo = N3.frac (318441296387) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082P08LogValue.hi = N3.frac (19902581245) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318441296387 : Int) * 1099511627776 = (318441296387 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082P08LogPositive.lo = q11EdgeS001G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19902581245 : Int) * 68719476736 = (19902581245 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G018082P08LogPositive.hi = q11EdgeS001G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P08AtanMagnitude : Rat := ((5767886496779428437671 : Rat) / 514094385850000000000)
def q11EdgeS001G018082P08AtanReduced : Rat := ((514094385850000000000 : Rat) / 5767886496779428437671)
def q11EdgeS001G018082P08AtanRatio : Rat := ((514094385850000000000 : Rat) / 5767886496779428437671)
def q11EdgeS001G018082P08AtanDown : Rat := ((97999978905 : Rat) / 1099511627776)
def q11EdgeS001G018082P08AtanUp : Rat := ((48999989453 : Rat) / 549755813888)
def q11EdgeS001G018082P08AtanIndex : Nat := 0
theorem q11EdgeS001G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P08AtanArgument = q11EdgeS001G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P08AtanArgument = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (5767886496779428437671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5767886496779428437671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P08AtanMagnitude = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5767886496779428437671 : Int) * 514094385850000000000 = (5767886496779428437671 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P08AtanArgument = q11EdgeS001G018082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P08AtanMagnitude = q11EdgeS001G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P08AtanMagnitude = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (5767886496779428437671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5253792110929428437670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (5767886496779428437671 : Int) = (514094385850000000000 : Int) * 1 * (5767886496779428437671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P08AtanMagnitude) = N3.frac (514094385850000000000) (5767886496779428437671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P08AtanReduced = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hInt14 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 5767886496779428437671 = (514094385850000000000 : Int) * 5767886496779428437671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P08AtanMagnitude) = q11EdgeS001G018082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P08AtanIndex_exact : atIdx q11EdgeS001G018082P08AtanReduced = q11EdgeS001G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P08AtanReduced = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5767886496779428437671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5767886496779428437670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 5767886496779428437671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1655131409979428437670 rfl
  have hBridge13 : q11EdgeS001G018082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P08AtanIndex]
theorem q11EdgeS001G018082P08AtanRatio_exact : (q11EdgeS001G018082P08AtanReduced - (q11EdgeS001G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P08AtanReduced * ((q11EdgeS001G018082P08AtanIndex : Rat) / 4)) = q11EdgeS001G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P08AtanReduced = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 5767886496779428437671) * (5767886496779428437671 : Int) = (514094385850000000000 : Int) * 5767886496779428437671 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P08AtanReduced - ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (5767886496779428437671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5767886496779428437671 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P08AtanReduced * ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P08AtanReduced * ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (5767886496779428437671 : Int) = (514094385850000000000 : Int) * 5767886496779428437671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P08AtanReduced - ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P08AtanReduced * ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (5767886496779428437671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P08AtanRatio = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hInt35 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5767886496779428437671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 5767886496779428437671 = (514094385850000000000 : Int) * 5767886496779428437671 := rfl
  have hBridge38 : ((q11EdgeS001G018082P08AtanReduced - ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P08AtanReduced * ((q11EdgeS001G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P08AtanDown_exact : rdn q11EdgeS001G018082P08AtanRatio = q11EdgeS001G018082P08AtanDown := by
  have hBridge1 : q11EdgeS001G018082P08AtanRatio = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hInt2 : 0 < (5767886496779428437671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97999978905 : Int) * 5767886496779428437671 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5618184039884892669745 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((97999978905 : Int)+1) * 5767886496779428437671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149702456894535767925 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P08AtanRatio) = N3.frac (97999978905) 1099511627776 := root129_rdn_cert (97999978905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97999978905 : Int) * 1099511627776 = (97999978905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P08AtanRatio) = q11EdgeS001G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P08AtanUp_exact : rup q11EdgeS001G018082P08AtanRatio = q11EdgeS001G018082P08AtanUp := by
  have hBridge1 : q11EdgeS001G018082P08AtanRatio = N3.frac (514094385850000000000) (5767886496779428437671) := rfl
  have hInt2 : 0 < (5767886496779428437671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97999978906 : Int)-1) * 5767886496779428437671 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5618184039884892669744 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (97999978906 : Int) * 5767886496779428437671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149702456894535767926 rfl
  have hBridge5 : (rup q11EdgeS001G018082P08AtanRatio) = N3.frac (97999978906) 1099511627776 := root129_rup_cert (97999978906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P08AtanUp = N3.frac (48999989453) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97999978906 : Int) * 549755813888 = (48999989453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P08AtanRatio) = q11EdgeS001G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P08AtanH0 : Rat := ((198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G018082P08AtanH1 : Rat := ((163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G018082P08AtanH2 : Rat := ((135279968958568687586189501310242325558662032663101232480008979024702288877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G018082P08AtanH3 : Rat := ((15977829231114779652045192810804548257964395311911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G018082P08AtanH4 : Rat := ((13211748052972496916776711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P08AtanP1 : Rat := ((9603995865380444999025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P08AtanP2 : Rat := ((92236736582244682620136796460533132250950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P08AtanP3 : Rat := ((885841236772063169461132419053036215808422095769358731583448140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P08AtanP4 : Rat := ((8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P08AtanP5 : Rat := ((81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P08AtanP6 : Rat := ((784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P08AtanH6_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 6 0 = q11EdgeS001G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P08AtanH5_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 5 1 = q11EdgeS001G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9603995865380444999025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH6)) = q11EdgeS001G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 5 0 q11EdgeS001G018082P08AtanH6 q11EdgeS001G018082P08AtanH5 q11EdgeS001G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c86dbf11cbf76a5a : q11EdgeS001G018082P08AtanH4 = N3.frac (13211748052972496916776711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanH4_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 4 2 = q11EdgeS001G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH4 = N3.frac (13211748052972496916776711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c86dbf11cbf76a5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9603995865380444999025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9603995865380444999025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH5) = N3.frac (-9603995865380444999025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9603995865380444999025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13211748052972496916776711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH5)) = N3.frac (13211748052972496916776711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13211748052972496916776711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13211748052972496916776711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH5)) = q11EdgeS001G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 4 1 q11EdgeS001G018082P08AtanH5 q11EdgeS001G018082P08AtanH4 q11EdgeS001G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be6f285be1b839cd : q11EdgeS001G018082P08AtanH3 = N3.frac (15977829231114779652045192810804548257964395311911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanH3_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 3 3 = q11EdgeS001G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH3 = N3.frac (15977829231114779652045192810804548257964395311911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be6f285be1b839cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH4 = N3.frac (13211748052972496916776711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c86dbf11cbf76a5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9603995865380444999025 : Int) * (13211748052972496916776711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14098397075021778313620049867794994035837522975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH4) = N3.frac (-14098397075021778313620049867794994035837522975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14098397075021778313620049867794994035837522975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15977829231114779652045192810804548257964395311911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH4)) = N3.frac (15977829231114779652045192810804548257964395311911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15977829231114779652045192810804548257964395311911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15977829231114779652045192810804548257964395311911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH4)) = q11EdgeS001G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 3 2 q11EdgeS001G018082P08AtanH4 q11EdgeS001G018082P08AtanH3 q11EdgeS001G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f026ef6621531502 : q11EdgeS001G018082P08AtanH2 = N3.frac (135279968958568687586189501310242325558662032663101232480008979024702288877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanH2_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 2 4 = q11EdgeS001G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH2 = N3.frac (135279968958568687586189501310242325558662032663101232480008979024702288877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f026ef6621531502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH3 = N3.frac (15977829231114779652045192810804548257964395311911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be6f285be1b839cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9603995865380444999025 : Int) * (15977829231114779652045192810804548257964395311911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-153451005873381158344881249392480032010845479264285459070939694965886775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH3) = N3.frac (-153451005873381158344881249392480032010845479264285459070939694965886775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-153451005873381158344881249392480032010845479264285459070939694965886775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135279968958568687586189501310242325558662032663101232480008979024702288877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH3)) = N3.frac (135279968958568687586189501310242325558662032663101232480008979024702288877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135279968958568687586189501310242325558662032663101232480008979024702288877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135279968958568687586189501310242325558662032663101232480008979024702288877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH3)) = q11EdgeS001G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 2 3 q11EdgeS001G018082P08AtanH3 q11EdgeS001G018082P08AtanH2 q11EdgeS001G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b222953e994d2e41 : q11EdgeS001G018082P08AtanH1 = N3.frac (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanH1_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 1 5 = q11EdgeS001G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH1 = N3.frac (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b222953e994d2e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH2 = N3.frac (135279968958568687586189501310242325558662032663101232480008979024702288877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f026ef6621531502
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9603995865380444999025 : Int) * (135279968958568687586189501310242325558662032663101232480008979024702288877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-259845652509377723910957099260820554248562870879719616882245599252089165917557520269545106668985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH2) = N3.frac (-259845652509377723910957099260820554248562870879719616882245599252089165917557520269545106668985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-259845652509377723910957099260820554248562870879719616882245599252089165917557520269545106668985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH2)) = N3.frac (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH2)) = q11EdgeS001G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 1 4 q11EdgeS001G018082P08AtanH2 q11EdgeS001G018082P08AtanH1 q11EdgeS001G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc24f86e1647928a : q11EdgeS001G018082P08AtanH0 = N3.frac (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanH0_exact : hsum (-q11EdgeS001G018082P08AtanDown ^ 2) 0 6 = q11EdgeS001G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge8 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (-9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P08AtanH0 = N3.frac (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc24f86e1647928a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P08AtanH1 = N3.frac (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b222953e994d2e41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9603995865380444999025 : Int) * (163691464808381943172683800077273051161662559608823104435275467004554651387356649790959445374109397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-524030717072589599580181962358925452519857369960770200040202151865320885436947997296749914427562953164936998433969445975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH1) = N3.frac (-524030717072589599580181962358925452519857369960770200040202151865320885436947997296749914427562953164936998433969445975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-524030717072589599580181962358925452519857369960770200040202151865320885436947997296749914427562953164936998433969445975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH1)) = N3.frac (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P08AtanDown ^ 2)) * q11EdgeS001G018082P08AtanH1)) = q11EdgeS001G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P08AtanDown ^ 2) 0 5 q11EdgeS001G018082P08AtanH1 q11EdgeS001G018082P08AtanH0 q11EdgeS001G018082P08AtanH1_exact hBridge33
theorem q11EdgeS001G018082P08AtanP0_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4167d6594afce69c : q11EdgeS001G018082P08AtanP1 = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP1_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP1 = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4167d6594afce69c
  have hBridge2 : q11EdgeS001G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP0 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9603995865380444999025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9603995865380444999025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP0 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 0 q11EdgeS001G018082P08AtanP0 q11EdgeS001G018082P08AtanP1 q11EdgeS001G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4642d7863e72a9d : q11EdgeS001G018082P08AtanP2 = N3.frac (92236736582244682620136796460533132250950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP2_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP2 = N3.frac (92236736582244682620136796460533132250950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4642d7863e72a9d
  have hBridge2 : q11EdgeS001G018082P08AtanP1 = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4167d6594afce69c
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9603995865380444999025 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (92236736582244682620136796460533132250950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP1 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (92236736582244682620136796460533132250950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92236736582244682620136796460533132250950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (92236736582244682620136796460533132250950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP1 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 1 q11EdgeS001G018082P08AtanP1 q11EdgeS001G018082P08AtanP2 q11EdgeS001G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40a07a869b70c765 : q11EdgeS001G018082P08AtanP3 = N3.frac (885841236772063169461132419053036215808422095769358731583448140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP3_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP3 = N3.frac (885841236772063169461132419053036215808422095769358731583448140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a07a869b70c765
  have hBridge2 : q11EdgeS001G018082P08AtanP2 = N3.frac (92236736582244682620136796460533132250950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4642d7863e72a9d
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92236736582244682620136796460533132250950625 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (885841236772063169461132419053036215808422095769358731583448140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP2 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (885841236772063169461132419053036215808422095769358731583448140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (885841236772063169461132419053036215808422095769358731583448140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (885841236772063169461132419053036215808422095769358731583448140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP2 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 2 q11EdgeS001G018082P08AtanP2 q11EdgeS001G018082P08AtanP3 q11EdgeS001G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d114d49d79da6331 : q11EdgeS001G018082P08AtanP4 = N3.frac (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP4_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP4 = N3.frac (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d114d49d79da6331
  have hBridge2 : q11EdgeS001G018082P08AtanP3 = N3.frac (885841236772063169461132419053036215808422095769358731583448140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a07a869b70c765
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (885841236772063169461132419053036215808422095769358731583448140625 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP3 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP3 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 3 q11EdgeS001G018082P08AtanP3 q11EdgeS001G018082P08AtanP4 q11EdgeS001G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe5708a3992cbd58 : q11EdgeS001G018082P08AtanP5 = N3.frac (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP5_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP5 = N3.frac (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe5708a3992cbd58
  have hBridge2 : q11EdgeS001G018082P08AtanP4 = N3.frac (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d114d49d79da6331
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8507615575342394495483562397455685965261361694490080085640842984266578680191216187890625 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP4 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP4 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 4 q11EdgeS001G018082P08AtanP4 q11EdgeS001G018082P08AtanP5 q11EdgeS001G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b267ebf67d03df0 : q11EdgeS001G018082P08AtanP6 = N3.frac (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanP6_exact : (q11EdgeS001G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P08AtanP6 = N3.frac (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b267ebf67d03df0
  have hBridge2 : q11EdgeS001G018082P08AtanP5 = N3.frac (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe5708a3992cbd58
  have hBridge3 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97999978905 : Int) * (97999978905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9603995865380444999025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P08AtanDown ^ 2) = (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanDown) := pow_two q11EdgeS001G018082P08AtanDown
  have hBridge10 : (q11EdgeS001G018082P08AtanDown ^ 2) = N3.frac (9603995865380444999025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81707104809834632493089106528509303794312206467686687359743952762064284127903074294148058601681238044931640625 : Int) * (9603995865380444999025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P08AtanP5 * (q11EdgeS001G018082P08AtanDown ^ 2)) = N3.frac (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P08AtanP5 * (q11EdgeS001G018082P08AtanDown ^ 2)) = q11EdgeS001G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P08AtanDown ^ 2) 5 q11EdgeS001G018082P08AtanP5 q11EdgeS001G018082P08AtanP6 q11EdgeS001G018082P08AtanP5_exact hBridge19
def q11EdgeS001G018082P08AtanSeries : QI := ⟨((305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Rat) / (1001 * 2 ^ 520)), ((305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G018082P08AtanShifted : QI := ⟨((305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Rat) / (1001 * 2 ^ 520)), ((305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G018082P08AtanPositive : QI := ⟨((485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G018082P08AtanValue : QI := ⟨((203670891129 : Rat) / 137438953472), ((814683564517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aa67faa9e3dd2d94 : q11EdgeS001G018082P08AtanSeries.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3143752a38484a16 : q11EdgeS001G018082P08AtanSeries.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanSeries_exact : atser q11EdgeS001G018082P08AtanRatio = q11EdgeS001G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P08AtanRatio q11EdgeS001G018082P08AtanDown q11EdgeS001G018082P08AtanUp q11EdgeS001G018082P08AtanH0 q11EdgeS001G018082P08AtanP6 q11EdgeS001G018082P08AtanSeries
    q11EdgeS001G018082P08AtanDown_exact q11EdgeS001G018082P08AtanUp_exact q11EdgeS001G018082P08AtanH0_exact q11EdgeS001G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08AtanDown = N3.frac (97999978905) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P08AtanUp = N3.frac (48999989453) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P08AtanH0 = N3.frac (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc24f86e1647928a
  have hBridge7 : q11EdgeS001G018082P08AtanP6 = N3.frac (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b267ebf67d03df0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97999978905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97999978905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (97999978905 : Int) * (198309209895619371803925594281872988870867488677889440287920568301764546009859823989185942288143050067399607243467587543977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (19434298386437915688694060035813141533234313659483491488138472819888537183243164672947235292360566338227520338065108778360986759805185 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) = N3.frac (19434298386437915688694060035813141533234313659483491488138472819888537183243164672947235292360566338227520338065108778360986759805185) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97999978905 : Int) * (784714696765858481207135529745592376707080084651419737708673350252203981561379449273813156583455952949526422241530826548769775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) = N3.frac (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat)) = N3.frac (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((19434298386437915688694060035813141533234313659483491488138472819888537183243164672947235292360566338227520338065108778360986759805185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) - ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat))) = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((19434298386437915688694060035813141533234313659483491488138472819888537183243164672947235292360566338227520338065108778360986759805185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (76902023729497602882514620850544052934022661659984748573750621360251666622772194991534206914090145261050261909410143816686651941982838134765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (305430126370982313888972325967162469095839156372072141829214029531418967352863101767274127377764513064959686340548851108746022328196371202363218444808269146405 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) + ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat))) = N3.frac (305430126370982313888972325967162469095839156372072141829214029531418967352863101767274127377764513064959686340548851108746022328196371202363218444808269146405) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48999989453 : Int) * 1099511627776 - (97999978905 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P08AtanUp - q11EdgeS001G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((305430126370982313888972325967162469095839156372072141829214029531418967352863101767274127377764513064959686340548851108746022328196371202363218444808269146405 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) + ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P08AtanUp - q11EdgeS001G018082P08AtanDown)) = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P08AtanSeries.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa67faa9e3dd2d94
  have hBridge52 : q11EdgeS001G018082P08AtanSeries.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3143752a38484a16
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) - ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat))) = q11EdgeS001G018082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanH0) + ((q11EdgeS001G018082P08AtanDown * q11EdgeS001G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P08AtanUp - q11EdgeS001G018082P08AtanDown)) = q11EdgeS001G018082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55db8e145d34b93b : q11EdgeS001G018082P08AtanShifted.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e5ce7950f6177dd : q11EdgeS001G018082P08AtanShifted.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanShifted_exact : atanS q11EdgeS001G018082P08AtanReduced = q11EdgeS001G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P08AtanReduced q11EdgeS001G018082P08AtanRatio q11EdgeS001G018082P08AtanIndex q11EdgeS001G018082P08AtanSeries q11EdgeS001G018082P08AtanShifted
    q11EdgeS001G018082P08AtanIndex_exact q11EdgeS001G018082P08AtanRatio_exact q11EdgeS001G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08AtanSeries.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa67faa9e3dd2d94
  have hBridge5 : q11EdgeS001G018082P08AtanSeries.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3143752a38484a16
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P08AtanSeries.lo) = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P08AtanSeries.hi) = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P08AtanShifted.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55db8e145d34b93b
  have hBridge17 : q11EdgeS001G018082P08AtanShifted.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e5ce7950f6177dd
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P08AtanSeries.lo) = q11EdgeS001G018082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P08AtanSeries.hi) = q11EdgeS001G018082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5e50c5ae8e462e0 : q11EdgeS001G018082P08AtanPositive.lo = N3.frac (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e14f216553159104 : q11EdgeS001G018082P08AtanPositive.hi = N3.frac (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P08AtanPositive_exact : atanP q11EdgeS001G018082P08AtanMagnitude = q11EdgeS001G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P08AtanMagnitude q11EdgeS001G018082P08AtanReduced q11EdgeS001G018082P08AtanShifted q11EdgeS001G018082P08AtanPositive
    q11EdgeS001G018082P08AtanReduced_exact q11EdgeS001G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08AtanMagnitude = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (5767886496779428437671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5253792110929428437670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P08AtanShifted.lo = N3.frac (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55db8e145d34b93b
  have hBridge24 : q11EdgeS001G018082P08AtanShifted.hi = N3.frac (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e5ce7950f6177dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (305430126374107184187838634190775447922862115844126488570021665653428983469448098877832712763504939474126241803679837866798550357714714626018186018399865612581 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P08AtanShifted.hi) = N3.frac (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (305430126370970470977317983336318561844228172587920302339318391880138609757173623010614220459735816797094916458178649368411973166048601457964153087735515240155 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P08AtanShifted.lo) = N3.frac (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P08AtanPositive.lo = N3.frac (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e50c5ae8e462e0
  have hBridge46 : q11EdgeS001G018082P08AtanPositive.hi = N3.frac (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14f216553159104
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P08AtanShifted.hi) = q11EdgeS001G018082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P08AtanShifted.lo) = q11EdgeS001G018082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P08AtanValue_exact : atanI q11EdgeS001G018082P08AtanArgument = q11EdgeS001G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P08AtanArgument q11EdgeS001G018082P08AtanMagnitude q11EdgeS001G018082P08AtanPositive q11EdgeS001G018082P08AtanValue
    q11EdgeS001G018082P08AtanMagnitude_exact q11EdgeS001G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08AtanArgument = N3.frac (5767886496779428437671) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (5767886496779428437671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5767886496779428437671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P08AtanPositive.lo = N3.frac (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e50c5ae8e462e0
  have hBridge10 : q11EdgeS001G018082P08AtanPositive.hi = N3.frac (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14f216553159104
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1629367129032 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80897494935028932775193610256324402341862897431944490000378801323335000382372333899907250361285420831297103530111219748084738641332426650770545573662980088901416527748661248 rfl
  have hInt13 : (485569090601152032216348895985796155648133117273180529780888912318179570928231584233929832941258427341014555854393970403114044045770175210243170160154739982045159725465874923 : Int) * 1099511627776 < ((1629367129032 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 246768904915374868413126678396118272795022971376966295426898664623087992637735589043908085880537585299506653551057543359937908738910701193867640038033557511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P08AtanPositive.lo) = N3.frac (1629367129032) 1099511627776 := root129_rdn_cert (1629367129032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1629367129034 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82139316029480413958267530960187914064409958219052030751361445842646619330493956848656815414286205964916668740191145790572485798964451965182463169141989567319828135344603135 rfl
  have hInt17 : (485569090601451172500667801529975474733290144518311771842210174259316788974351667153415908735499546434668046955301913987767637224607311861786971535127430685777360968465763861 : Int) * 1099511627776 ≤ (1629367129034 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245527083820923387230052757692254761072475910589858754675916020103776373689613966095158520827536800165887088340977617317450161581278675879455722442554548032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G018082P08AtanPositive.hi) = N3.frac (1629367129034) 1099511627776 := root129_rup_cert (1629367129034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P08AtanValue.lo = N3.frac (203670891129) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G018082P08AtanValue.hi = N3.frac (814683564517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629367129032 : Int) * 137438953472 = (203670891129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P08AtanPositive.lo) = q11EdgeS001G018082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629367129034 : Int) * 549755813888 = (814683564517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P08AtanPositive.hi) = q11EdgeS001G018082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P08 : EV := ⟨⟨((-228830851297 : Rat) / 274877906944), ((-915323403153 : Rat) / 1099511627776)⟩, ⟨((318441296387 : Rat) / 2199023255552), ((19902581245 : Rat) / 137438953472)⟩, ⟨((203670891129 : Rat) / 137438953472), ((814683564517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G018082P08AtU_exact : edge q11EdgeS001G018082P08U q11EdgeS001G018082Y = q11EdgeS001G018082P08 := by
  refine q11Edge082_exact q11EdgeS001G018082P08U q11EdgeS001G018082Y q11EdgeS001G018082P08LogArgument q11EdgeS001G018082P08AtanArgument q11EdgeS001G018082P08LogValue q11EdgeS001G018082P08AtanValue q11EdgeS001G018082P08
    q11EdgeS001G018082P08LogArgument_exact q11EdgeS001G018082P08AtanArgument_exact q11EdgeS001G018082P08LogValue_exact q11EdgeS001G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P08U = N3.frac (5767886496779428437671) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (5767886496779428437671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5767886496779428437671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P08LogValue.lo = N3.frac (318441296387) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082P08LogValue.hi = N3.frac (19902581245) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318441296387 : Int) * (2199023255552 : Int) = (318441296387 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) = N3.frac (318441296387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19902581245 : Int) * (137438953472 : Int) = (19902581245 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) = N3.frac (19902581245) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P08AtanValue.lo = N3.frac (203670891129) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G018082P08AtanValue.hi = N3.frac (814683564517) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318441296387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880581959165 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880581959165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5767886496779428437671 : Int) * (-1880581959165 : Int) * (2203456325370503772851151044608000 : Int) = (-2169396657670961198836848853940943 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2169396657670961198836848853940943) (2203456325370503772851151044608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075906408872316295337476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (203670891129 : Int) * (1075906408872316295337476096 : Int) = (163603221391383543944765625 : Int) * 1002015926756259329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.lo) = N3.frac (163603221391383543944765625) (1075906408872316295337476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075906408872316295337476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2169396657670961198836848853940943 : Int) * 1075906408872316295337476096 + (163603221391383543944765625 : Int) * 2203456325370503772851151044608000) * (2203456325370503772851151044608000 : Int) = (-1834337260261407700837968853940943 : Int) * 2203456325370503772851151044608000 * 1075906408872316295337476096 := rfl
  have hBridge57 : ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.lo)) = N3.frac (-1834337260261407700837968853940943) (2203456325370503772851151044608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19902581245 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117536372227 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117536372227) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5767886496779428437671 : Int) * (-117536372227 : Int) * (688580101678282429015984701440000 : Int) = (-677936454248553937566407724963317 : Int) * 5010079633781296645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (-677936454248553937566407724963317) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (814683564517 : Int) * (4303625635489265181349904384 : Int) = (654412885566337448256953125 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.hi) = N3.frac (654412885566337448256953125) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-677936454248553937566407724963317 : Int) * 4303625635489265181349904384 + (654412885566337448256953125 : Int) * 688580101678282429015984701440000) * (688580101678282429015984701440000 : Int) = (-573230392557939945845295224963317 : Int) * 688580101678282429015984701440000 * 4303625635489265181349904384 := rfl
  have hBridge77 : ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.hi)) = N3.frac (-573230392557939945845295224963317) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2203456325370503772851151044608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-915323405188 : Int) * 2203456325370503772851151044608000 ≤ (-1834337260261407700837968853940943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978648679580067793722416123871232 rfl
  have hInt80 : (-1834337260261407700837968853940943 : Int) * 1099511627776 < ((-915323405188 : Int)+1) * 2203456325370503772851151044608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224807645790435979128734920736767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.lo))) = N3.frac (-915323405188) 1099511627776 := root129_rdn_cert (-915323405188 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688580101678282429015984701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-915323403153 : Int)-1) * 688580101678282429015984701440000 < (-573230392557939945845295224963317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236793530858711315764659783467007 rfl
  have hInt84 : (-573230392557939945845295224963317 : Int) * 1099511627776 ≤ (-915323403153 : Int) * 688580101678282429015984701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451786570819571113251324917972992 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.hi))) = N3.frac (-915323403153) 1099511627776 := root129_rup_cert (-915323403153 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P08.g.lo = N3.frac (-228830851297) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-915323405188 : Int) * 274877906944 = (-228830851297 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.lo))) = q11EdgeS001G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P08.g.hi = N3.frac (-915323403153) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-915323403153 : Int) * 1099511627776 = (-915323403153 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P08AtanValue.hi))) = q11EdgeS001G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P08.l.lo = N3.frac (318441296387) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318441296387 : Int) * 2199023255552 = (318441296387 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.lo) = q11EdgeS001G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P08.l.hi = N3.frac (19902581245) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19902581245 : Int) * 137438953472 = (19902581245 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P08LogValue.hi) = q11EdgeS001G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P08.a.lo = N3.frac (203670891129) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203670891129 : Int) * 137438953472 = (203670891129 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G018082P08AtanValue.lo = q11EdgeS001G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P08.a.hi = N3.frac (814683564517) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814683564517 : Int) * 549755813888 = (814683564517 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G018082P08AtanValue.hi = q11EdgeS001G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P08_exact : edge (q11EdgeS001G018082X - pinnedEdge 8) q11EdgeS001G018082Y = q11EdgeS001G018082P08 := by
  rw [q11EdgeS001G018082P08U_exact]
  exact q11EdgeS001G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
