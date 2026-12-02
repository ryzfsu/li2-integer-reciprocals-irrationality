/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P07U : Rat := ((794477563195495944403 : Rat) / 630016810543055250625)
def q11EdgeS002G036082P07LogArgument : Rat := ((647637508526575776886178086556020867026409 : Rat) / 396921181566843973599935017731381562890625)
def q11EdgeS002G036082P07AtanArgument : Rat := ((18476222399895254521 : Rat) / 2982090956250000000)
theorem q11EdgeS002G036082P07U_exact : q11EdgeS002G036082X - pinnedEdge 7 = q11EdgeS002G036082P07U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (36 : Int) * 5040134484344442005000) * (630016810543055250625 : Int) = (794477563195495944403 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 7) = N3.frac (794477563195495944403) (630016810543055250625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P07U = N3.frac (794477563195495944403) (630016810543055250625) := rfl
  have hInt9 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (794477563195495944403 : Int) * 630016810543055250625 = (794477563195495944403 : Int) * 630016810543055250625 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 7) = q11EdgeS002G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P07LogArgument_exact : q11EdgeS002G036082P07U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P07LogArgument := by
  have hBridge1 : q11EdgeS002G036082P07U = N3.frac (794477563195495944403) (630016810543055250625) := rfl
  have hInt2 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (794477563195495944403 : Int) * (794477563195495944403 : Int) * (396921181566843973599935017731381562890625 : Int) = (631194598421053252009576524056020867026409 : Int) * 630016810543055250625 * 630016810543055250625 := rfl
  have hBridge6 : (q11EdgeS002G036082P07U * q11EdgeS002G036082P07U) = N3.frac (631194598421053252009576524056020867026409) (396921181566843973599935017731381562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07U ^ 2) = (q11EdgeS002G036082P07U * q11EdgeS002G036082P07U) := pow_two q11EdgeS002G036082P07U
  have hBridge8 : (q11EdgeS002G036082P07U ^ 2) = N3.frac (631194598421053252009576524056020867026409) (396921181566843973599935017731381562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((631194598421053252009576524056020867026409 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 396921181566843973599935017731381562890625) * (396921181566843973599935017731381562890625 : Int) = (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P07U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P07LogArgument = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := rfl
  have hInt23 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 = (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 := rfl
  have hBridge26 : ((q11EdgeS002G036082P07U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P07AtanArgument_exact : q11EdgeS002G036082P07U / q11EdgeS002G036082Y = q11EdgeS002G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P07U = N3.frac (794477563195495944403) (630016810543055250625) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (794477563195495944403 : Int) * 1008026896868888401 * (2982090956250000000 : Int) = (18476222399895254521 : Int) * 630016810543055250625 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P07U / q11EdgeS002G036082Y) = N3.frac (18476222399895254521) (2982090956250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P07AtanArgument = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hInt10 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18476222399895254521 : Int) * 2982090956250000000 = (18476222399895254521 : Int) * 2982090956250000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P07U / q11EdgeS002G036082Y) = q11EdgeS002G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P07LogK : Int := 1
def q11EdgeS002G036082P07LogDown : Rat := ((224252636379 : Rat) / 274877906944)
def q11EdgeS002G036082P07LogUp : Rat := ((897010545517 : Rat) / 1099511627776)
def q11EdgeS002G036082P07LogY : Rat := ((-50625270565 : Rat) / 499130543323)
theorem q11EdgeS002G036082P07LogK_exact : logRed q11EdgeS002G036082P07LogArgument = q11EdgeS002G036082P07LogK := by
  have hBridge1 : q11EdgeS002G036082P07LogArgument = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := rfl
  have hInt2 : (396921181566843973599935017731381562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (150057183186667976978382038047161184945114 : Int) * 647637508526575776886178086556020867026409 + (-244841204674191634759441507398224089095657 : Int) * 396921181566843973599935017731381562890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P07LogArgument.num = (647637508526575776886178086556020867026409 : Int) ∧ q11EdgeS002G036082P07LogArgument.den = (396921181566843973599935017731381562890625 : Nat) := N3.canonical hInt2 (150057183186667976978382038047161184945114) (-244841204674191634759441507398224089095657) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 647637508526575776886178086556020867026409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (647637508526575776886178086556020867026409 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 647637508526575776886178086556020867026409 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 396921181566843973599935017731381562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (396921181566843973599935017731381562890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 396921181566843973599935017731381562890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647637508526575776886178086556020867026409 : Int) * 1 * (396921181566843973599935017731381562890625 : Int) = (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P07LogArgument / pow2z (0 : Int)) = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (396921181566843973599935017731381562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396921181566843973599935017731381562890624 rfl
  have hInt41 : (4 : Int) * 396921181566843973599935017731381562890625 < (647637508526575776886178086556020867026409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355227799312351436258794188742536349516726 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 647637508526575776886178086556020867026409 : Int) - (Nat.log2 396921181566843973599935017731381562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G036082P07LogDown_exact : rdn (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK) = q11EdgeS002G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogArgument = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := rfl
  have hInt10 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793842363133687947199870035462763125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647637508526575776886178086556020867026409 : Int) * 1 * (793842363133687947199870035462763125781250 : Int) = (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK) = N3.frac (647637508526575776886178086556020867026409) (793842363133687947199870035462763125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793842363133687947199870035462763125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897010545516 : Int) * 793842363133687947199870035462763125781250 ≤ (647637508526575776886178086556020867026409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588419044863839429876108355901418185561384 rfl
  have hInt18 : (647637508526575776886178086556020867026409 : Int) * 1099511627776 < ((897010545516 : Int)+1) * 793842363133687947199870035462763125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205423318269848517323761679561344940219865 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK)) = N3.frac (897010545516) 1099511627776 := root129_rdn_cert (897010545516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P07LogDown = N3.frac (224252636379) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897010545516 : Int) * 274877906944 = (224252636379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK)) = q11EdgeS002G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P07LogUp_exact : rup (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK) = q11EdgeS002G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogArgument = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := rfl
  have hInt10 : (396921181566843973599935017731381562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793842363133687947199870035462763125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647637508526575776886178086556020867026409 : Int) * 1 * (793842363133687947199870035462763125781250 : Int) = (647637508526575776886178086556020867026409 : Int) * 396921181566843973599935017731381562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK) = N3.frac (647637508526575776886178086556020867026409) (793842363133687947199870035462763125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793842363133687947199870035462763125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897010545517 : Int)-1) * 793842363133687947199870035462763125781250 < (647637508526575776886178086556020867026409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588419044863839429876108355901418185561383 rfl
  have hInt18 : (647637508526575776886178086556020867026409 : Int) * 1099511627776 ≤ (897010545517 : Int) * 793842363133687947199870035462763125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205423318269848517323761679561344940219866 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK)) = N3.frac (897010545517) 1099511627776 := root129_rup_cert (897010545517 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P07LogUp = N3.frac (897010545517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897010545517 : Int) * 1099511627776 = (897010545517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P07LogArgument / pow2z q11EdgeS002G036082P07LogK)) = q11EdgeS002G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P07LogY_exact : logCoordinate q11EdgeS002G036082P07LogDown = q11EdgeS002G036082P07LogY := by
  have hBridge1 : q11EdgeS002G036082P07LogDown = N3.frac (224252636379) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((224252636379 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-50625270565 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P07LogDown - (1 : Rat)) = N3.frac (-50625270565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((224252636379 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (499130543323 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P07LogDown + (1 : Rat)) = N3.frac (499130543323) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50625270565 : Int) * 274877906944 * (499130543323 : Int) = (-50625270565 : Int) * 274877906944 * (499130543323 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P07LogDown - (1 : Rat)) / (q11EdgeS002G036082P07LogDown + (1 : Rat))) = N3.frac (-50625270565) (499130543323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P07LogDown = ((q11EdgeS002G036082P07LogDown - (1 : Rat)) / (q11EdgeS002G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P07LogDown = N3.frac (-50625270565) (499130543323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt23 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50625270565 : Int) * 499130543323 = (-50625270565 : Int) * 499130543323 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P07LogDown = q11EdgeS002G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P07LogH0 : Rat := ((667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732 : Rat) / 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757)
def q11EdgeS002G036082P07LogH1 : Rat := ((895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151 : Rat) / 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133)
def q11EdgeS002G036082P07LogH2 : Rat := ((10795015496585268253219706035709967675467725597020054784408212378397805152 : Rat) / 53578199851268411779152964880728578098064767810597656438371520297420106385)
def q11EdgeS002G036082P07LogH3 : Rat := ((6194152580691311484862696296452118778302391676159 : Rat) / 43012018165971492863965497946453481189556519719013)
def q11EdgeS002G036082P07LogH4 : Rat := ((2763510554235060077478644 : Rat) / 24663998628513404808350571)
def q11EdgeS002G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P07LogP1 : Rat := ((2562918019779455419225 : Rat) / 249131299277913179882329)
def q11EdgeS002G036082P07LogP2 : Rat := ((6568548776110245039485453781109220499600625 : Rat) / 62066404279901144103846317383049756406286464241)
def q11EdgeS002G036082P07LogP3 : Rat := ((16834652022093234682185507696066114080714472966191044104447015625 : Rat) / 15462683939760003399466945131523399162500654490792974441088461846297289)
def q11EdgeS002G036082P07LogP4 : Rat := ((43145833024139398014356652176150233733229419993239379745098343909959260125784500390625 : Rat) / 3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081)
def q11EdgeS002G036082P07LogP5 : Rat := ((110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625 : Rat) / 959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649)
def q11EdgeS002G036082P07LogP6 : Rat := ((283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625 : Rat) / 239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521)
theorem q11EdgeS002G036082P07LogH6_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 6 0 = q11EdgeS002G036082P07LogH6 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P07LogH5_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 5 1 = q11EdgeS002G036082P07LogH5 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 249131299277913179882329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH6)) = q11EdgeS002G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 5 0 q11EdgeS002G036082P07LogH6 q11EdgeS002G036082P07LogH5 q11EdgeS002G036082P07LogH6_exact hBridge32
theorem q11EdgeS002G036082P07LogH4_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 4 2 = q11EdgeS002G036082P07LogH4 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH4 = N3.frac (2763510554235060077478644) (24663998628513404808350571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2740444292057044978705619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (1 : Int) * (2740444292057044978705619 : Int) = (2562918019779455419225 : Int) * 249131299277913179882329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH5) = N3.frac (2562918019779455419225) (2740444292057044978705619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2740444292057044978705619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24663998628513404808350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2740444292057044978705619 + (2562918019779455419225 : Int) * 9) * (24663998628513404808350571 : Int) = (2763510554235060077478644 : Int) * 9 * 2740444292057044978705619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH5)) = N3.frac (2763510554235060077478644) (24663998628513404808350571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24663998628513404808350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24663998628513404808350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763510554235060077478644 : Int) * 24663998628513404808350571 = (2763510554235060077478644 : Int) * 24663998628513404808350571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH5)) = q11EdgeS002G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 4 1 q11EdgeS002G036082P07LogH5 q11EdgeS002G036082P07LogH4 q11EdgeS002G036082P07LogH5_exact hBridge32
theorem q11EdgeS002G036082P07LogH3_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 3 3 = q11EdgeS002G036082P07LogH3 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH3 = N3.frac (6194152580691311484862696296452118778302391676159) (43012018165971492863965497946453481189556519719013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH4 = N3.frac (2763510554235060077478644) (24663998628513404808350571) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24663998628513404808350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6144574023710213266280785420921925884222359959859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (2763510554235060077478644 : Int) * (6144574023710213266280785420921925884222359959859 : Int) = (7082650997299745511701553647170413440004530900 : Int) * 249131299277913179882329 * 24663998628513404808350571 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH4) = N3.frac (7082650997299745511701553647170413440004530900) (6144574023710213266280785420921925884222359959859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6144574023710213266280785420921925884222359959859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43012018165971492863965497946453481189556519719013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6144574023710213266280785420921925884222359959859 + (7082650997299745511701553647170413440004530900 : Int) * 7) * (43012018165971492863965497946453481189556519719013 : Int) = (6194152580691311484862696296452118778302391676159 : Int) * 7 * 6144574023710213266280785420921925884222359959859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH4)) = N3.frac (6194152580691311484862696296452118778302391676159) (43012018165971492863965497946453481189556519719013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43012018165971492863965497946453481189556519719013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43012018165971492863965497946453481189556519719013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6194152580691311484862696296452118778302391676159 : Int) * 43012018165971492863965497946453481189556519719013 = (6194152580691311484862696296452118778302391676159 : Int) * 43012018165971492863965497946453481189556519719013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH4)) = q11EdgeS002G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 3 2 q11EdgeS002G036082P07LogH4 q11EdgeS002G036082P07LogH3 q11EdgeS002G036082P07LogH4_exact hBridge32
theorem q11EdgeS002G036082P07LogH2_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 2 4 = q11EdgeS002G036082P07LogH2 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH2 = N3.frac (10795015496585268253219706035709967675467725597020054784408212378397805152) (53578199851268411779152964880728578098064767810597656438371520297420106385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH3 = N3.frac (6194152580691311484862696296452118778302391676159) (43012018165971492863965497946453481189556519719013) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43012018165971492863965497946453481189556519719013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10715639970253682355830592976145715619612953562119531287674304059484021277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (6194152580691311484862696296452118778302391676159 : Int) * (10715639970253682355830592976145715619612953562119531287674304059484021277 : Int) = (15875105266317179477822611912850411170954406980104699346781663782756775 : Int) * 249131299277913179882329 * 43012018165971492863965497946453481189556519719013 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH3) = N3.frac (15875105266317179477822611912850411170954406980104699346781663782756775) (10715639970253682355830592976145715619612953562119531287674304059484021277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10715639970253682355830592976145715619612953562119531287674304059484021277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53578199851268411779152964880728578098064767810597656438371520297420106385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10715639970253682355830592976145715619612953562119531287674304059484021277 + (15875105266317179477822611912850411170954406980104699346781663782756775 : Int) * 5) * (53578199851268411779152964880728578098064767810597656438371520297420106385 : Int) = (10795015496585268253219706035709967675467725597020054784408212378397805152 : Int) * 5 * 10715639970253682355830592976145715619612953562119531287674304059484021277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH3)) = N3.frac (10795015496585268253219706035709967675467725597020054784408212378397805152) (53578199851268411779152964880728578098064767810597656438371520297420106385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53578199851268411779152964880728578098064767810597656438371520297420106385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53578199851268411779152964880728578098064767810597656438371520297420106385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10795015496585268253219706035709967675467725597020054784408212378397805152 : Int) * 53578199851268411779152964880728578098064767810597656438371520297420106385 = (10795015496585268253219706035709967675467725597020054784408212378397805152 : Int) * 53578199851268411779152964880728578098064767810597656438371520297420106385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH3)) = q11EdgeS002G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 2 3 q11EdgeS002G036082P07LogH3 q11EdgeS002G036082P07LogH2 q11EdgeS002G036082P07LogH3_exact hBridge32
theorem q11EdgeS002G036082P07LogH1_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 1 5 = q11EdgeS002G036082P07LogH1 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH1 = N3.frac (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151) (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH2 = N3.frac (10795015496585268253219706035709967675467725597020054784408212378397805152) (53578199851268411779152964880728578098064767810597656438371520297420106385) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53578199851268411779152964880728578098064767810597656438371520297420106385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (10795015496585268253219706035709967675467725597020054784408212378397805152 : Int) * (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) = (5533347947999370061111336237415316607491870772108625182901899593777590269409745887314404969440 : Int) * 249131299277913179882329 * 53578199851268411779152964880728578098064767810597656438371520297420106385 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH2) = N3.frac (5533347947999370061111336237415316607491870772108625182901899593777590269409745887314404969440) (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 + (5533347947999370061111336237415316607491870772108625182901899593777590269409745887314404969440 : Int) * 3) * (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) = (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151 : Int) * 3 * 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH2)) = N3.frac (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151) (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151 : Int) * 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 = (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151 : Int) * 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH2)) = q11EdgeS002G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 1 4 q11EdgeS002G036082P07LogH2 q11EdgeS002G036082P07LogH1 q11EdgeS002G036082P07LogH2_exact hBridge32
theorem q11EdgeS002G036082P07LogH0_exact : hsum (q11EdgeS002G036082P07LogY ^ 2) 0 6 = q11EdgeS002G036082P07LogH0 := by
  have hBridge1 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt2 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge6 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge8 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P07LogH0 = N3.frac (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732) (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P07LogH1 = N3.frac (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151) (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133) := rfl
  have hInt19 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2562918019779455419225 : Int) * (895400450742545644544058686692918224738206291866701896494546126566817846865689513319043269074151 : Int) * (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) = (2294837950126716896039721925430542735494271966866304787728838037555011076232097241347624362023588137498975845315952975 : Int) * 249131299277913179882329 * 2669601308383638823448842051366508724392143263283779813934932680919120769788839302295186592314133 := rfl
  have hBridge23 : ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH1) = N3.frac (2294837950126716896039721925430542735494271966866304787728838037555011076232097241347624362023588137498975845315952975) (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 + (2294837950126716896039721925430542735494271966866304787728838037555011076232097241347624362023588137498975845315952975 : Int) * 1) * (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) = (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732 : Int) * 1 * 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH1)) = N3.frac (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732) (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732 : Int) * 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 = (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732 : Int) * 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P07LogY ^ 2) * q11EdgeS002G036082P07LogH1)) = q11EdgeS002G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 0 5 q11EdgeS002G036082P07LogH1 q11EdgeS002G036082P07LogH0 q11EdgeS002G036082P07LogH1_exact hBridge32
theorem q11EdgeS002G036082P07LogP0_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P07LogP0 := by
  have hBridge1 : q11EdgeS002G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P07LogP1_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P07LogP1 := by
  have hBridge1 : q11EdgeS002G036082P07LogP1 = N3.frac (2562918019779455419225) (249131299277913179882329) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2562918019779455419225 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 1 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP0 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562918019779455419225 : Int) * 249131299277913179882329 = (2562918019779455419225 : Int) * 249131299277913179882329 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP0 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 0 q11EdgeS002G036082P07LogP0 q11EdgeS002G036082P07LogP1 q11EdgeS002G036082P07LogP0_exact hBridge19
theorem q11EdgeS002G036082P07LogP2_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P07LogP2 := by
  have hBridge1 : q11EdgeS002G036082P07LogP2 = N3.frac (6568548776110245039485453781109220499600625) (62066404279901144103846317383049756406286464241) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP1 = N3.frac (2562918019779455419225) (249131299277913179882329) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62066404279901144103846317383049756406286464241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2562918019779455419225 : Int) * (2562918019779455419225 : Int) * (62066404279901144103846317383049756406286464241 : Int) = (6568548776110245039485453781109220499600625 : Int) * 249131299277913179882329 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP1 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (6568548776110245039485453781109220499600625) (62066404279901144103846317383049756406286464241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62066404279901144103846317383049756406286464241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62066404279901144103846317383049756406286464241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6568548776110245039485453781109220499600625 : Int) * 62066404279901144103846317383049756406286464241 = (6568548776110245039485453781109220499600625 : Int) * 62066404279901144103846317383049756406286464241 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP1 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 1 q11EdgeS002G036082P07LogP1 q11EdgeS002G036082P07LogP2 q11EdgeS002G036082P07LogP1_exact hBridge19
theorem q11EdgeS002G036082P07LogP3_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P07LogP3 := by
  have hBridge1 : q11EdgeS002G036082P07LogP3 = N3.frac (16834652022093234682185507696066114080714472966191044104447015625) (15462683939760003399466945131523399162500654490792974441088461846297289) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP2 = N3.frac (6568548776110245039485453781109220499600625) (62066404279901144103846317383049756406286464241) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (62066404279901144103846317383049756406286464241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15462683939760003399466945131523399162500654490792974441088461846297289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6568548776110245039485453781109220499600625 : Int) * (2562918019779455419225 : Int) * (15462683939760003399466945131523399162500654490792974441088461846297289 : Int) = (16834652022093234682185507696066114080714472966191044104447015625 : Int) * 62066404279901144103846317383049756406286464241 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP2 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (16834652022093234682185507696066114080714472966191044104447015625) (15462683939760003399466945131523399162500654490792974441088461846297289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15462683939760003399466945131523399162500654490792974441088461846297289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15462683939760003399466945131523399162500654490792974441088461846297289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16834652022093234682185507696066114080714472966191044104447015625 : Int) * 15462683939760003399466945131523399162500654490792974441088461846297289 = (16834652022093234682185507696066114080714472966191044104447015625 : Int) * 15462683939760003399466945131523399162500654490792974441088461846297289 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP2 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 2 q11EdgeS002G036082P07LogP2 q11EdgeS002G036082P07LogP3 q11EdgeS002G036082P07LogP2_exact hBridge19
theorem q11EdgeS002G036082P07LogP4_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P07LogP4 := by
  have hBridge1 : q11EdgeS002G036082P07LogP4 = N3.frac (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625) (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP3 = N3.frac (16834652022093234682185507696066114080714472966191044104447015625) (15462683939760003399466945131523399162500654490792974441088461846297289) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (15462683939760003399466945131523399162500654490792974441088461846297289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16834652022093234682185507696066114080714472966191044104447015625 : Int) * (2562918019779455419225 : Int) * (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 : Int) = (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625 : Int) * 15462683939760003399466945131523399162500654490792974441088461846297289 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP3 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625) (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625 : Int) * 3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 = (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625 : Int) * 3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP3 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 3 q11EdgeS002G036082P07LogP3 q11EdgeS002G036082P07LogP4 q11EdgeS002G036082P07LogP3_exact hBridge19
theorem q11EdgeS002G036082P07LogP5_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P07LogP5 := by
  have hBridge1 : q11EdgeS002G036082P07LogP5 = N3.frac (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625) (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP4 = N3.frac (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625) (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43145833024139398014356652176150233733229419993239379745098343909959260125784500390625 : Int) * (2562918019779455419225 : Int) * (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 : Int) = (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625 : Int) * 3852238540236131058367737447859319948617811346729841001349109207675498946304241417453371706081 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP4 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625) (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625 : Int) * 959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 = (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625 : Int) * 959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP4 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 4 q11EdgeS002G036082P07LogP4 q11EdgeS002G036082P07LogP5 q11EdgeS002G036082P07LogP4_exact hBridge19
theorem q11EdgeS002G036082P07LogP6_exact : (q11EdgeS002G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P07LogP6 := by
  have hBridge1 : q11EdgeS002G036082P07LogP6 = N3.frac (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625) (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521) := rfl
  have hBridge2 : q11EdgeS002G036082P07LogP5 = N3.frac (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625) (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649) := rfl
  have hBridge3 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hInt4 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge8 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge10 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge9.trans hBridge8
  have hInt11 : (959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110579232935962378506449908578890492976584008542708138903030169938888104623471823316059535155856785634765625 : Int) * (2562918019779455419225 : Int) * (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 : Int) = (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625 : Int) * 959713192657478959687683622135754893826246361678503209065530563999325932568534204217437108367413369944840345553742649 * 249131299277913179882329 := rfl
  have hBridge15 : (q11EdgeS002G036082P07LogP5 * (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625) (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625 : Int) * 239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 = (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625 : Int) * 239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 := rfl
  have hBridge19 : (q11EdgeS002G036082P07LogP5 * (q11EdgeS002G036082P07LogY ^ 2)) = q11EdgeS002G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07LogY ^ 2) 5 q11EdgeS002G036082P07LogP5 q11EdgeS002G036082P07LogP6 q11EdgeS002G036082P07LogP5_exact hBridge19
def q11EdgeS002G036082P07LogPositive : QI := ⟨((269156825527 : Rat) / 549755813888), ((538313651057 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P07LogPositive_exact : logPos q11EdgeS002G036082P07LogArgument q11EdgeS002G036082P07LogK = q11EdgeS002G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P07LogArgument q11EdgeS002G036082P07LogK q11EdgeS002G036082P07LogDown q11EdgeS002G036082P07LogUp q11EdgeS002G036082P07LogY q11EdgeS002G036082P07LogH0 q11EdgeS002G036082P07LogP6 q11EdgeS002G036082P07LogPositive
    q11EdgeS002G036082P07LogDown_exact q11EdgeS002G036082P07LogUp_exact q11EdgeS002G036082P07LogY_exact q11EdgeS002G036082P07LogH0_exact q11EdgeS002G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07LogDown = N3.frac (224252636379) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P07LogUp = N3.frac (897010545517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P07LogY = N3.frac (-50625270565) (499130543323) := rfl
  have hBridge7 : q11EdgeS002G036082P07LogH0 = N3.frac (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732) (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757) := rfl
  have hBridge8 : q11EdgeS002G036082P07LogP6 = N3.frac (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625) (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (224252636379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224252636378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (499130543323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499130543322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50625270565 : Int) * 1 < (0 : Int) * 499130543323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50625270564 rfl
  have hBridge16 : q11EdgeS002G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082P07LogY) = N3.frac (50625270565) (499130543323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50625270565) (499130543323))
  have hInt18 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50625270565 : Int) * (667376080461759635959604472065508684157083000610069028670141518889087882346226300764031540460641053509273335314059608732 : Int) * (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) = (-33786094641985791706450879808700361539809455867046804639752656530600132269840593482898162956013698067253605336814236940595536573580 : Int) * 499130543323 * 665081242511632919063564750140078141421588728643202723882412680851532871269994203522683916098617465371774359468743655757 := rfl
  have hBridge22 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0) = N3.frac (-33786094641985791706450879808700361539809455867046804639752656530600132269840593482898162956013698067253605336814236940595536573580) (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33786094641985791706450879808700361539809455867046804639752656530600132269840593482898162956013698067253605336814236940595536573580 : Int) * (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) = (-67572189283971583412901759617400723079618911734093609279505313061200264539681186965796325912027396134507210673628473881191073147160 : Int) * 1 * 331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) = N3.frac (-67572189283971583412901759617400723079618911734093609279505313061200264539681186965796325912027396134507210673628473881191073147160) (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119339414918728210048868348743382139856046037706207368858495795892901030311217945367120014415261711855049208597022875517077411168024461484975323825998283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50625270565 : Int) * (283405508704967835345958261735314170335302113749786826739618469962489364896792166535167205545503643936728149715304072968994140625 : Int) * (119339414918728210048868348743382139856046037706207368858495795892901030311217945367120014415261711855049208597022875517077411168024461484975323825998283 : Int) = (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 499130543323 * 239094594620911940438623472460403526640796451122467404576238934379889981019481473602843612079942832016248049672597886827431223183559368749521 := rfl
  have hBridge32 : ((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) = N3.frac (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125) (119339414918728210048868348743382139856046037706207368858495795892901030311217945367120014415261711855049208597022875517077411168024461484975323825998283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (499130543323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50625270565 : Int) * (-50625270565 : Int) * (249131299277913179882329 : Int) = (2562918019779455419225 : Int) * 499130543323 * 499130543323 := rfl
  have hBridge37 : (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) = N3.frac (2562918019779455419225) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082P07LogY ^ 2) = (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogY) := pow_two q11EdgeS002G036082P07LogY
  have hBridge39 : (q11EdgeS002G036082P07LogY ^ 2) = N3.frac (2562918019779455419225) (249131299277913179882329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 249131299277913179882329 - (2562918019779455419225 : Int) * 1) * (249131299277913179882329 : Int) = (246568381258133724463104 : Int) * 1 * 249131299277913179882329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2)) = N3.frac (246568381258133724463104) (249131299277913179882329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (119339414918728210048868348743382139856046037706207368858495795892901030311217945367120014415261711855049208597022875517077411168024461484975323825998283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (249131299277913179882329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (118111720374318704886602999174903005448659887376837987060636451997543818024846478212082912073758694005939656957422288360323311301968568561418539481694208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (246568381258133724463104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 249131299277913179882329 * (118111720374318704886602999174903005448659887376837987060636451997543818024846478212082912073758694005939656957422288360323311301968568561418539481694208 : Int) = (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 119339414918728210048868348743382139856046037706207368858495795892901030311217945367120014415261711855049208597022875517077411168024461484975323825998283 * (246568381258133724463104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))) = N3.frac (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125) (118111720374318704886602999174903005448659887376837987060636451997543818024846478212082912073758694005939656957422288360323311301968568561418539481694208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (118111720374318704886602999174903005448659887376837987060636451997543818024846478212082912073758694005939656957422288360323311301968568561418539481694208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * (59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 : Int) = (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 1 * 118111720374318704886602999174903005448659887376837987060636451997543818024846478212082912073758694005939656957422288360323311301968568561418539481694208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2)))) = N3.frac (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125) (59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((897010545517 : Int) * 274877906944 - (224252636379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897010545516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224252636379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (897010545516 : Int) = (1 : Int) * 1099511627776 * (224252636379 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) / q11EdgeS002G036082P07LogDown) = N3.frac (1) (897010545516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-67572189283971583412901759617400723079618911734093609279505313061200264539681186965796325912027396134507210673628473881191073147160 : Int) * 59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 - (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511) * (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) = (-2776860888306161511696030383398115448039990357937458629795073978276153156248325066337870966878744641457828996549159364994157532061341720224304565850319315 : Int) * 331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 * 59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) = N3.frac (-2776860888306161511696030383398115448039990357937458629795073978276153156248325066337870966878744641457828996549159364994157532061341720224304565850319315) (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2776860888306161511696030383398115448039990357937458629795073978276153156248325066337870966878744641457828996549159364994157532061341720224304565850319315 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) * (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Int) = (3184788799791636966631874786637465588471662421994718592747125273714144846609674924292579540968969435682548453347858110430085556902041217770514332465214229213658756845329 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogK : Rat) * L2.lo)) = N3.frac (3184788799791636966631874786637465588471662421994718592747125273714144846609674924292579540968969435682548453347858110430085556902041217770514332465214229213658756845329) (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-67572189283971583412901759617400723079618911734093609279505313061200264539681186965796325912027396134507210673628473881191073147160 : Int) * 59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 + (14347480557800459424011507379547366288503166279599364814765961846722349498835116731415378368256090393490284320189096415301831225040283203125 : Int) * 331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511) * (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) = (-2776860888299532975678326571144222131630639474712170166973899071731731281875139340869409142948830736651694682787366853638230169517472274198335955010475565 : Int) * 331962361928767264040129558110607943085433613729534588182262189357530600334386423831337863597496281940150874230194330534200686860511 * 59055860187159352443301499587451502724329943688418993530318225998771909012423239106041456036879347002969828478711144180161655650984284280709269740847104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) = N3.frac (-2776860888299532975678326571144222131630639474712170166973899071731731281875139340869409142948830736651694682787366853638230169517472274198335955010475565) (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897010545516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2776860888299532975678326571144222131630639474712170166973899071731731281875139340869409142948830736651694682787366853638230169517472274198335955010475565 : Int) * 897010545516 + (1 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) * (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) = (-2776860888284324789139798881750646096604634219605719322121126296845932410508867840285351155166622831114865291444278390340902235380202875162958550649427501 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 * 897010545516 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) / q11EdgeS002G036082P07LogDown)) = N3.frac (-2776860888284324789139798881750646096604634219605719322121126296845932410508867840285351155166622831114865291444278390340902235380202875162958550649427501) (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2776860888284324789139798881750646096604634219605719322121126296845932410508867840285351155166622831114865291444278390340902235380202875162958550649427501 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024) * (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Int) = (3184788799802049527366563261936682412931577003644708962926906185361104882527415143531927057359765896109098022215255468280609184688544589661041751391581599661219945214191 : Int) * 13641903703233810414402646404701297129320216992024787505503510205716310981869768233495576344519129157686030378582274305617342455377369668843841310135681024 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) / q11EdgeS002G036082P07LogDown)) + ((q11EdgeS002G036082P07LogK : Rat) * L2.hi)) = N3.frac (3184788799802049527366563261936682412931577003644708962926906185361104882527415143531927057359765896109098022215255468280609184688544589661041751391581599661219945214191) (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538313651054 : Int) * 6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 ≤ (3184788799791636966631874786637465588471662421994718592747125273714144846609674924292579540968969435682548453347858110430085556902041217770514332465214229213658756845329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3214392801928091395236191276128483370138131531765155315821699779969725226074391437064174064984218229080648280501344887098264873570431661682422041219112231604271452258304 rfl
  have hInt115 : (3184788799791636966631874786637465588471662421994718592747125273714144846609674924292579540968969435682548453347858110430085556902041217770514332465214229213658756845329 : Int) * 1099511627776 < ((538313651054 : Int)+1) * 6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3290573792402605861997736643593738542875430190048422100361538347603436367300704041706833637137101140085740411678465782618256606692977794973004608892887768395728547741695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogK : Rat) * L2.lo))) = N3.frac (538313651054) 1099511627776 := root129_rdn_cert (538313651054 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538313651057 : Int)-1) * 6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 < (3184788799802049527366563261936682412931577003644708962926906185361104882527415143531927057359765896109098022215255468280609184688544589661041751391581599661219945214191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1653191215980484825277794756570373276009979899233720411457489658757376530682300774509615409436263243290952522972530029152288143710097607261626508365912104412687384969215 rfl
  have hInt119 : (3184788799802049527366563261936682412931577003644708962926906185361104882527415143531927057359765896109098022215255468280609184688544589661041751391581599661219945214191 : Int) * 1099511627776 ≤ (538313651057 : Int) * 6504966594330697257233927919722221913013561721813577416183238127573161593375095478771007702121319369166388692179810669716521480263409456655426650112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4851775378350212431956133163151848637003581822579857004725748468815785062692794704261392292685056125875436169207280640564233336553311849393800141746087895587312615030784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) / q11EdgeS002G036082P07LogDown)) + ((q11EdgeS002G036082P07LogK : Rat) * L2.hi))) = N3.frac (538313651057) 1099511627776 := root129_rup_cert (538313651057 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082P07LogPositive.lo = N3.frac (269156825527) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G036082P07LogPositive.hi = N3.frac (538313651057) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538313651054 : Int) * 549755813888 = (269156825527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogK : Rat) * L2.lo))) = q11EdgeS002G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538313651057 : Int) * 1099511627776 = (538313651057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082P07LogY * q11EdgeS002G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P07LogY) * q11EdgeS002G036082P07LogP6) / ((1 : Rat) - (q11EdgeS002G036082P07LogY ^ 2))))) + ((q11EdgeS002G036082P07LogUp - q11EdgeS002G036082P07LogDown) / q11EdgeS002G036082P07LogDown)) + ((q11EdgeS002G036082P07LogK : Rat) * L2.hi))) = q11EdgeS002G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082P07LogValue : QI := ⟨((269156825527 : Rat) / 549755813888), ((538313651057 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P07LogValue_exact : logI q11EdgeS002G036082P07LogArgument = q11EdgeS002G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P07LogArgument q11EdgeS002G036082P07LogK q11EdgeS002G036082P07LogPositive q11EdgeS002G036082P07LogValue q11EdgeS002G036082P07LogK_exact q11EdgeS002G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07LogArgument = N3.frac (647637508526575776886178086556020867026409) (396921181566843973599935017731381562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (396921181566843973599935017731381562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396921181566843973599935017731381562890624 rfl
  have hInt7 : (0 : Int) * 396921181566843973599935017731381562890625 < (647637508526575776886178086556020867026409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647637508526575776886178086556020867026408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P07LogPositive.lo = N3.frac (269156825527) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G036082P07LogPositive.hi = N3.frac (538313651057) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P07LogValue.lo = N3.frac (269156825527) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G036082P07LogValue.hi = N3.frac (538313651057) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269156825527 : Int) * 549755813888 = (269156825527 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G036082P07LogPositive.lo = q11EdgeS002G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (538313651057 : Int) * 1099511627776 = (538313651057 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P07LogPositive.hi = q11EdgeS002G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P07AtanMagnitude : Rat := ((18476222399895254521 : Rat) / 2982090956250000000)
def q11EdgeS002G036082P07AtanReduced : Rat := ((2982090956250000000 : Rat) / 18476222399895254521)
def q11EdgeS002G036082P07AtanRatio : Rat := ((-6547858574895254521 : Rat) / 76886980555831018084)
def q11EdgeS002G036082P07AtanDown : Rat := ((-93636745625 : Rat) / 1099511627776)
def q11EdgeS002G036082P07AtanUp : Rat := ((-11704593203 : Rat) / 137438953472)
def q11EdgeS002G036082P07AtanIndex : Nat := 1
theorem q11EdgeS002G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P07AtanArgument = q11EdgeS002G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P07AtanArgument = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2982090956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982090956249999999 rfl
  have hInt5 : (0 : Int) * 2982090956250000000 ≤ (18476222399895254521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18476222399895254521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P07AtanMagnitude = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hInt8 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18476222399895254521 : Int) * 2982090956250000000 = (18476222399895254521 : Int) * 2982090956250000000 := rfl
  have hBridge11 : q11EdgeS002G036082P07AtanArgument = q11EdgeS002G036082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P07AtanMagnitude = q11EdgeS002G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P07AtanMagnitude = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2982090956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982090956249999999 rfl
  have hInt5 : (1 : Int) * 2982090956250000000 < (18476222399895254521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15494131443645254520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2982090956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2982090956250000000 * (18476222399895254521 : Int) = (2982090956250000000 : Int) * 1 * (18476222399895254521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P07AtanMagnitude) = N3.frac (2982090956250000000) (18476222399895254521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P07AtanReduced = N3.frac (2982090956250000000) (18476222399895254521) := rfl
  have hInt14 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2982090956250000000 : Int) * 18476222399895254521 = (2982090956250000000 : Int) * 18476222399895254521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P07AtanMagnitude) = q11EdgeS002G036082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P07AtanIndex_exact : atIdx q11EdgeS002G036082P07AtanReduced = q11EdgeS002G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P07AtanReduced = N3.frac (2982090956250000000) (18476222399895254521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (18476222399895254521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18476222399895254520 rfl
  have hInt12 : (1 : Int) * 18476222399895254521 ≤ (2982090956250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5380505250104745479 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18476222399895254521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18476222399895254520 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2982090956250000000 : Int) * 8 < (3 : Int) * 18476222399895254521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31571939549685763562 rfl
  have hBridge25 : q11EdgeS002G036082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G036082P07AtanIndex]
theorem q11EdgeS002G036082P07AtanRatio_exact : (q11EdgeS002G036082P07AtanReduced - (q11EdgeS002G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P07AtanReduced * ((q11EdgeS002G036082P07AtanIndex : Rat) / 4)) = q11EdgeS002G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P07AtanReduced = N3.frac (2982090956250000000) (18476222399895254521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G036082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G036082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73904889599581018084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2982090956250000000 : Int) * 4 - (1 : Int) * 18476222399895254521) * (73904889599581018084 : Int) = (-6547858574895254521 : Int) * 18476222399895254521 * 4 := rfl
  have hBridge16 : (q11EdgeS002G036082P07AtanReduced - ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6547858574895254521) (73904889599581018084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2982090956250000000 : Int) * (1 : Int) * (18476222399895254521 : Int) = (745522739062500000 : Int) * 18476222399895254521 * 4 := rfl
  have hBridge22 : (q11EdgeS002G036082P07AtanReduced * ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (745522739062500000) (18476222399895254521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18476222399895254521 + (745522739062500000 : Int) * 1) * (18476222399895254521 : Int) = (19221745138957754521 : Int) * 1 * 18476222399895254521 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P07AtanReduced * ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19221745138957754521) (18476222399895254521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73904889599581018084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18476222399895254521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76886980555831018084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19221745138957754521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6547858574895254521 : Int) * 18476222399895254521 * (76886980555831018084 : Int) = (-6547858574895254521 : Int) * 73904889599581018084 * (19221745138957754521 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P07AtanReduced - ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P07AtanReduced * ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6547858574895254521) (76886980555831018084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P07AtanRatio = N3.frac (-6547858574895254521) (76886980555831018084) := rfl
  have hInt35 : (76886980555831018084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76886980555831018084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6547858574895254521 : Int) * 76886980555831018084 = (-6547858574895254521 : Int) * 76886980555831018084 := rfl
  have hBridge38 : ((q11EdgeS002G036082P07AtanReduced - ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P07AtanReduced * ((q11EdgeS002G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P07AtanDown_exact : rdn q11EdgeS002G036082P07AtanRatio = q11EdgeS002G036082P07AtanDown := by
  have hBridge1 : q11EdgeS002G036082P07AtanRatio = N3.frac (-6547858574895254521) (76886980555831018084) := rfl
  have hInt2 : 0 < (76886980555831018084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93636745625 : Int) * 76886980555831018084 ≤ (-6547858574895254521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50549243733749707204 rfl
  have hInt4 : (-6547858574895254521 : Int) * 1099511627776 < ((-93636745625 : Int)+1) * 76886980555831018084 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26337736822081310879 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P07AtanRatio) = N3.frac (-93636745625) 1099511627776 := root129_rdn_cert (-93636745625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93636745625 : Int) * 1099511627776 = (-93636745625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P07AtanRatio) = q11EdgeS002G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P07AtanUp_exact : rup q11EdgeS002G036082P07AtanRatio = q11EdgeS002G036082P07AtanUp := by
  have hBridge1 : q11EdgeS002G036082P07AtanRatio = N3.frac (-6547858574895254521) (76886980555831018084) := rfl
  have hInt2 : 0 < (76886980555831018084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93636745624 : Int)-1) * 76886980555831018084 < (-6547858574895254521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50549243733749707203 rfl
  have hInt4 : (-6547858574895254521 : Int) * 1099511627776 ≤ (-93636745624 : Int) * 76886980555831018084 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26337736822081310880 rfl
  have hBridge5 : (rup q11EdgeS002G036082P07AtanRatio) = N3.frac (-93636745624) 1099511627776 := root129_rup_cert (-93636745624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P07AtanUp = N3.frac (-11704593203) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93636745624 : Int) * 137438953472 = (-11704593203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P07AtanRatio) = q11EdgeS002G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P07AtanH0 : Rat := ((1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G036082P07AtanH1 : Rat := ((491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G036082P07AtanH2 : Rat := ((1218117548718281089541688059479718147210995073639275038678081318083381207893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G036082P07AtanH3 : Rat := ((143877330761653000493674469741990507182856746363999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G036082P07AtanH4 : Rat := ((13219273454579752312002311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P07AtanP1 : Rat := ((8767840131240956640625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082P07AtanP2 : Rat := ((76875020566999435768063699946411285400390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082P07AtanP3 : Rat := ((674027890417311573885387683333430513364934580805838108062744140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082P07AtanP4 : Rat := ((5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082P07AtanP5 : Rat := ((51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082P07AtanP6 : Rat := ((454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082P07AtanH6_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 6 0 = q11EdgeS002G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P07AtanH5_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 5 1 = q11EdgeS002G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8767840131240956640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH6)) = q11EdgeS002G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 5 0 q11EdgeS002G036082P07AtanH6 q11EdgeS002G036082P07AtanH5 q11EdgeS002G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6f85c7c7f8abd19 : q11EdgeS002G036082P07AtanH4 = N3.frac (13219273454579752312002311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanH4_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 4 2 = q11EdgeS002G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH4 = N3.frac (13219273454579752312002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f85c7c7f8abd19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8767840131240956640625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8767840131240956640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH5) = N3.frac (-8767840131240956640625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8767840131240956640625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219273454579752312002311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH5)) = N3.frac (13219273454579752312002311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219273454579752312002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219273454579752312002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH5)) = q11EdgeS002G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 4 1 q11EdgeS002G036082P07AtanH5 q11EdgeS002G036082P07AtanH4 q11EdgeS002G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7865176f34debca2 : q11EdgeS002G036082P07AtanH3 = N3.frac (143877330761653000493674469741990507182856746363999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanH3_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 3 3 = q11EdgeS002G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH3 = N3.frac (143877330761653000493674469741990507182856746363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7865176f34debca2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH4 = N3.frac (13219273454579752312002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f85c7c7f8abd19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8767840131240956640625 : Int) * (13219273454579752312002311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115904476300912629784332670988787394725796484375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH4) = N3.frac (-115904476300912629784332670988787394725796484375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115904476300912629784332670988787394725796484375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143877330761653000493674469741990507182856746363999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH4)) = N3.frac (143877330761653000493674469741990507182856746363999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143877330761653000493674469741990507182856746363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143877330761653000493674469741990507182856746363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH4)) = q11EdgeS002G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 3 2 q11EdgeS002G036082P07AtanH4 q11EdgeS002G036082P07AtanH3 q11EdgeS002G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58b9fc30c6afc727 : q11EdgeS002G036082P07AtanH2 = N3.frac (1218117548718281089541688059479718147210995073639275038678081318083381207893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanH2_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 2 4 = q11EdgeS002G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH2 = N3.frac (1218117548718281089541688059479718147210995073639275038678081318083381207893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58b9fc30c6afc727
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH3 = N3.frac (143877330761653000493674469741990507182856746363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7865176f34debca2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8767840131240956640625 : Int) * (143877330761653000493674469741990507182856746363999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1261493434627850171907421707024876851490253379105779860038355882480859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH3) = N3.frac (-1261493434627850171907421707024876851490253379105779860038355882480859375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1261493434627850171907421707024876851490253379105779860038355882480859375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218117548718281089541688059479718147210995073639275038678081318083381207893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH3)) = N3.frac (1218117548718281089541688059479718147210995073639275038678081318083381207893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218117548718281089541688059479718147210995073639275038678081318083381207893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218117548718281089541688059479718147210995073639275038678081318083381207893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH3)) = q11EdgeS002G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 2 3 q11EdgeS002G036082P07AtanH3 q11EdgeS002G036082P07AtanH2 q11EdgeS002G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e290f88c12bfc726 : q11EdgeS002G036082P07AtanH1 = N3.frac (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanH1_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 1 5 = q11EdgeS002G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH1 = N3.frac (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e290f88c12bfc726
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH2 = N3.frac (1218117548718281089541688059479718147210995073639275038678081318083381207893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58b9fc30c6afc727
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8767840131240956640625 : Int) * (1218117548718281089541688059479718147210995073639275038678081318083381207893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2136051985644201212529506750250043545477887280234309297575160555430626634792288590695630402890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH2) = N3.frac (-2136051985644201212529506750250043545477887280234309297575160555430626634792288590695630402890625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2136051985644201212529506750250043545477887280234309297575160555430626634792288590695630402890625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH2)) = N3.frac (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH2)) = q11EdgeS002G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 1 4 q11EdgeS002G036082P07AtanH2 q11EdgeS002G036082P07AtanH1 q11EdgeS002G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df4afae7c84167f3 : q11EdgeS002G036082P07AtanH0 = N3.frac (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanH0_exact : hsum (-q11EdgeS002G036082P07AtanDown ^ 2) 0 6 = q11EdgeS002G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge8 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (-8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P07AtanH0 = N3.frac (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df4afae7c84167f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P07AtanH1 = N3.frac (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e290f88c12bfc726
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8767840131240956640625 : Int) * (491276953312086027820720507374916494927746857384152480560191450851502130020535678464608611679458431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4307437786803497686337460954371155410225462257589595537334530320647458847330055324744088088037138188693821903853093359375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH1) = N3.frac (-4307437786803497686337460954371155410225462257589595537334530320647458847330055324744088088037138188693821903853093359375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4307437786803497686337460954371155410225462257589595537334530320647458847330055324744088088037138188693821903853093359375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH1)) = N3.frac (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P07AtanDown ^ 2)) * q11EdgeS002G036082P07AtanH1)) = q11EdgeS002G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P07AtanDown ^ 2) 0 5 q11EdgeS002G036082P07AtanH1 q11EdgeS002G036082P07AtanH0 q11EdgeS002G036082P07AtanH1_exact hBridge33
theorem q11EdgeS002G036082P07AtanP0_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c9dfce7f2e54fc4 : q11EdgeS002G036082P07AtanP1 = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP1_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP1 = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c9dfce7f2e54fc4
  have hBridge2 : q11EdgeS002G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP0 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8767840131240956640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8767840131240956640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP0 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 0 q11EdgeS002G036082P07AtanP0 q11EdgeS002G036082P07AtanP1 q11EdgeS002G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30a618a0a6cfa900 : q11EdgeS002G036082P07AtanP2 = N3.frac (76875020566999435768063699946411285400390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP2_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP2 = N3.frac (76875020566999435768063699946411285400390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30a618a0a6cfa900
  have hBridge2 : q11EdgeS002G036082P07AtanP1 = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c9dfce7f2e54fc4
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8767840131240956640625 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76875020566999435768063699946411285400390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP1 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (76875020566999435768063699946411285400390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76875020566999435768063699946411285400390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76875020566999435768063699946411285400390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP1 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 1 q11EdgeS002G036082P07AtanP1 q11EdgeS002G036082P07AtanP2 q11EdgeS002G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50c73ed359d218c5 : q11EdgeS002G036082P07AtanP3 = N3.frac (674027890417311573885387683333430513364934580805838108062744140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP3_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP3 = N3.frac (674027890417311573885387683333430513364934580805838108062744140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50c73ed359d218c5
  have hBridge2 : q11EdgeS002G036082P07AtanP2 = N3.frac (76875020566999435768063699946411285400390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30a618a0a6cfa900
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76875020566999435768063699946411285400390625 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (674027890417311573885387683333430513364934580805838108062744140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP2 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (674027890417311573885387683333430513364934580805838108062744140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674027890417311573885387683333430513364934580805838108062744140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (674027890417311573885387683333430513364934580805838108062744140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP2 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 2 q11EdgeS002G036082P07AtanP2 q11EdgeS002G036082P07AtanP3 q11EdgeS002G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_857250de3066bf01 : q11EdgeS002G036082P07AtanP4 = N3.frac (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP4_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP4 = N3.frac (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_857250de3066bf01
  have hBridge2 : q11EdgeS002G036082P07AtanP3 = N3.frac (674027890417311573885387683333430513364934580805838108062744140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50c73ed359d218c5
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674027890417311573885387683333430513364934580805838108062744140625 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP3 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP3 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 3 q11EdgeS002G036082P07AtanP3 q11EdgeS002G036082P07AtanP4 q11EdgeS002G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_821141fb0a3c7908 : q11EdgeS002G036082P07AtanP5 = N3.frac (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP5_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP5 = N3.frac (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_821141fb0a3c7908
  have hBridge2 : q11EdgeS002G036082P07AtanP4 = N3.frac (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_857250de3066bf01
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5909768787176586250805584750611326403932779984036373484225510098063386976718902587890625 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP4 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP4 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 4 q11EdgeS002G036082P07AtanP4 q11EdgeS002G036082P07AtanP5 q11EdgeS002G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed0d7bfdba89c402 : q11EdgeS002G036082P07AtanP6 = N3.frac (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanP6_exact : (q11EdgeS002G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P07AtanP6 = N3.frac (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed0d7bfdba89c402
  have hBridge2 : q11EdgeS002G036082P07AtanP5 = N3.frac (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_821141fb0a3c7908
  have hBridge3 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93636745625 : Int) * (-93636745625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8767840131240956640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P07AtanDown ^ 2) = (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanDown) := pow_two q11EdgeS002G036082P07AtanDown
  have hBridge10 : (q11EdgeS002G036082P07AtanDown ^ 2) = N3.frac (8767840131240956640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51815907938562069147224587856981291829037778195794659251967368574312715059415124860606738366186618804931640625 : Int) * (8767840131240956640625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P07AtanP5 * (q11EdgeS002G036082P07AtanDown ^ 2)) = N3.frac (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P07AtanP5 * (q11EdgeS002G036082P07AtanDown ^ 2)) = q11EdgeS002G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P07AtanDown ^ 2) 5 q11EdgeS002G036082P07AtanP5 q11EdgeS002G036082P07AtanP6 q11EdgeS002G036082P07AtanP5_exact hBridge19
def q11EdgeS002G036082P07AtanSeries : QI := ⟨((-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125 : Rat) / (9009 * 2 ^ 520)), ((-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G036082P07AtanShifted : QI := ⟨((2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G036082P07AtanPositive : QI := ⟨((20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G036082P07AtanValue : QI := ⟨((775581646781 : Rat) / 549755813888), ((387790823391 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c7c0f13af5cc5db1 : q11EdgeS002G036082P07AtanSeries.lo = N3.frac (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94aad578d39d0266 : q11EdgeS002G036082P07AtanSeries.hi = N3.frac (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanSeries_exact : atser q11EdgeS002G036082P07AtanRatio = q11EdgeS002G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P07AtanRatio q11EdgeS002G036082P07AtanDown q11EdgeS002G036082P07AtanUp q11EdgeS002G036082P07AtanH0 q11EdgeS002G036082P07AtanP6 q11EdgeS002G036082P07AtanSeries
    q11EdgeS002G036082P07AtanDown_exact q11EdgeS002G036082P07AtanUp_exact q11EdgeS002G036082P07AtanH0_exact q11EdgeS002G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07AtanDown = N3.frac (-93636745625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P07AtanUp = N3.frac (-11704593203) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G036082P07AtanH0 = N3.frac (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df4afae7c84167f3
  have hBridge7 : q11EdgeS002G036082P07AtanP6 = N3.frac (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed0d7bfdba89c402
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-93636745625 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93636745624 rfl
  have hBridge11 : q11EdgeS002G036082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-93636745625 : Int) * (1785191727727424154945214525243716073500260652173062298854312403762021343210340892553600141735098378996387076273260919550193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-167159543701067074933085638311300983104067710058725637955098979485346685550007511025576913149613353048434539455036805713175011360655625 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) = N3.frac (-167159543701067074933085638311300983104067710058725637955098979485346685550007511025576913149613353048434539455036805713175011360655625) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G036082P07AtanDown) = N3.frac (93636745625) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93636745625) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93636745625 : Int) * (454313597060411379411242873757140054247278202812762893685142489483997911395295568630143057419795130869033528142608702182769775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) = N3.frac (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat)) = N3.frac (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-167159543701067074933085638311300983104067710058725637955098979485346685550007511025576913149613353048434539455036805713175011360655625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) - (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat))) = N3.frac (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-167159543701067074933085638311300983104067710058725637955098979485346685550007511025576913149613353048434539455036805713175011360655625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (42540446721924488091785911235091311287051089925385838579434606129692349937352579981510435174977125508797277664285729770199395716190338134765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2627085348877829702117037360259630085881483627505781547423367398995044898527890187540885142196927670456804226183732604120313273883698050607350031388411863741875 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) + (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat))) = N3.frac (-2627085348877829702117037360259630085881483627505781547423367398995044898527890187540885142196927670456804226183732604120313273883698050607350031388411863741875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11704593203 : Int) * 1099511627776 - (-93636745625 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G036082P07AtanUp - q11EdgeS002G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2627085348877829702117037360259630085881483627505781547423367398995044898527890187540885142196927670456804226183732604120313273883698050607350031388411863741875 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) + (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P07AtanUp - q11EdgeS002G036082P07AtanDown)) = N3.frac (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G036082P07AtanSeries.lo = N3.frac (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7c0f13af5cc5db1
  have hBridge53 : q11EdgeS002G036082P07AtanSeries.hi = N3.frac (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94aad578d39d0266
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) - (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat))) = q11EdgeS002G036082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G036082P07AtanDown * q11EdgeS002G036082P07AtanH0) + (((-q11EdgeS002G036082P07AtanDown) * q11EdgeS002G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P07AtanUp - q11EdgeS002G036082P07AtanDown)) = q11EdgeS002G036082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_689ddbe15beff74e : q11EdgeS002G036082P07AtanShifted.lo = N3.frac (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4fbc56a3a8b87dc : q11EdgeS002G036082P07AtanShifted.hi = N3.frac (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanShifted_exact : atanS q11EdgeS002G036082P07AtanReduced = q11EdgeS002G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P07AtanReduced q11EdgeS002G036082P07AtanRatio q11EdgeS002G036082P07AtanIndex q11EdgeS002G036082P07AtanSeries q11EdgeS002G036082P07AtanShifted
    q11EdgeS002G036082P07AtanIndex_exact q11EdgeS002G036082P07AtanRatio_exact q11EdgeS002G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G036082P07AtanSeries.lo = N3.frac (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7c0f13af5cc5db1
  have hBridge9 : q11EdgeS002G036082P07AtanSeries.hi = N3.frac (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94aad578d39d0266
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2627085348877888663176193947600125301154455464063225400234003983767315994891985941137898312872782043919956744479687797147155973905159546969812671197066648898125 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G036082P07AtanSeries.lo) = N3.frac (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2627085348849705869427240586247113276438276992257292426756098673896954753478625213545857873725263832774305227015553723297840521618032959794455323226087495546291 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G036082P07AtanSeries.hi) = N3.frac (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G036082P07AtanShifted.lo = N3.frac (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_689ddbe15beff74e
  have hBridge21 : q11EdgeS002G036082P07AtanShifted.hi = N3.frac (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4fbc56a3a8b87dc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G036082P07AtanSeries.lo) = q11EdgeS002G036082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G036082P07AtanSeries.hi) = q11EdgeS002G036082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G036082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_21491102f55e7101 : q11EdgeS002G036082P07AtanPositive.lo = N3.frac (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24859cdb50fd42f0 : q11EdgeS002G036082P07AtanPositive.hi = N3.frac (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P07AtanPositive_exact : atanP q11EdgeS002G036082P07AtanMagnitude = q11EdgeS002G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P07AtanMagnitude q11EdgeS002G036082P07AtanReduced q11EdgeS002G036082P07AtanShifted q11EdgeS002G036082P07AtanPositive
    q11EdgeS002G036082P07AtanReduced_exact q11EdgeS002G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07AtanMagnitude = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2982090956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982090956249999999 rfl
  have hInt7 : (1 : Int) * 2982090956250000000 < (18476222399895254521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15494131443645254520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P07AtanShifted.lo = N3.frac (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_689ddbe15beff74e
  have hBridge24 : q11EdgeS002G036082P07AtanShifted.hi = N3.frac (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4fbc56a3a8b87dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2359515534309940947808514331842472824086957808728566005576582308413388058895576367121502399764035487239271424570475141609097779668712464200795825663996481509090627556659098033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P07AtanShifted.hi) = N3.frac (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2359515534296502344497548639573563041849690116112648206116988701231194169350805435450434686175918033416552014023765547867153507266687032460314553938881372734933351679243128399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P07AtanShifted.lo) = N3.frac (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P07AtanPositive.lo = N3.frac (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21491102f55e7101
  have hBridge46 : q11EdgeS002G036082P07AtanPositive.hi = N3.frac (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24859cdb50fd42f0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P07AtanShifted.hi) = q11EdgeS002G036082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P07AtanShifted.lo) = q11EdgeS002G036082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P07AtanValue_exact : atanI q11EdgeS002G036082P07AtanArgument = q11EdgeS002G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P07AtanArgument q11EdgeS002G036082P07AtanMagnitude q11EdgeS002G036082P07AtanPositive q11EdgeS002G036082P07AtanValue
    q11EdgeS002G036082P07AtanMagnitude_exact q11EdgeS002G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07AtanArgument = N3.frac (18476222399895254521) (2982090956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2982090956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982090956249999999 rfl
  have hInt7 : (0 : Int) * 2982090956250000000 ≤ (18476222399895254521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18476222399895254521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P07AtanPositive.lo = N3.frac (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21491102f55e7101
  have hBridge10 : q11EdgeS002G036082P07AtanPositive.hi = N3.frac (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24859cdb50fd42f0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1551163293562 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12279521953691890876794964902399413346075533603114492939580476631810518917248267102744641446411559374062720941208905478006368859166935926311125841575809449672957197164899991552 rfl
  have hInt13 : (20801857444150555982164454296022925632842475005203360552311200018259229095289125285487103547935851864247405401427377952801131435791019631206307946314618462634394292175486914127 : Int) * 1099511627776 < ((1551163293562 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2465466039576280176679448086960507035084330493286492404647009335778515768656589429727048684470475901823448127443688861854650272944004826697592510950534742327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P07AtanPositive.lo) = N3.frac (1551163293562) 1099511627776 := root129_rdn_cert (1551163293562 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1551163293564 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12310434642960979990479557723107667555185085891857410445254452655642732849367233670001395027032732001520344832644395941771065147711701579214180650090987046813317128443444330495 rfl
  have hInt17 : (20801857444163994585549144928258176270347114762766077953676592945923427911555033646996116434953493600732483262628497722922506553536308034646094313700288275173595159815534604721 : Int) * 1099511627776 ≤ (1551163293564 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2434553350307191062994855266252252825974778204543574898973033311946301836537622862470295103849303274365824236008198398089953984399239173794537702435357145186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G036082P07AtanPositive.hi) = N3.frac (1551163293564) 1099511627776 := root129_rup_cert (1551163293564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P07AtanValue.lo = N3.frac (775581646781) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G036082P07AtanValue.hi = N3.frac (387790823391) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551163293562 : Int) * 549755813888 = (775581646781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P07AtanPositive.lo) = q11EdgeS002G036082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551163293564 : Int) * 274877906944 = (387790823391 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P07AtanPositive.hi) = q11EdgeS002G036082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P07 : EV := ⟨⟨((-731397513373 : Rat) / 1099511627776), ((-365698756685 : Rat) / 549755813888)⟩, ⟨((269156825527 : Rat) / 1099511627776), ((538313651057 : Rat) / 2199023255552)⟩, ⟨((775581646781 : Rat) / 549755813888), ((387790823391 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G036082P07AtU_exact : edge q11EdgeS002G036082P07U q11EdgeS002G036082Y = q11EdgeS002G036082P07 := by
  refine q11Edge082_exact q11EdgeS002G036082P07U q11EdgeS002G036082Y q11EdgeS002G036082P07LogArgument q11EdgeS002G036082P07AtanArgument q11EdgeS002G036082P07LogValue q11EdgeS002G036082P07AtanValue q11EdgeS002G036082P07
    q11EdgeS002G036082P07LogArgument_exact q11EdgeS002G036082P07AtanArgument_exact q11EdgeS002G036082P07LogValue_exact q11EdgeS002G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P07U = N3.frac (794477563195495944403) (630016810543055250625) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (630016810543055250625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630016810543055250624 rfl
  have hInt18 : (0 : Int) * 630016810543055250625 ≤ (794477563195495944403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794477563195495944403 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P07LogValue.lo = N3.frac (269156825527) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G036082P07LogValue.hi = N3.frac (538313651057) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269156825527 : Int) * (1099511627776 : Int) = (269156825527 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) = N3.frac (269156825527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (538313651057 : Int) * (2199023255552 : Int) = (538313651057 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) = N3.frac (538313651057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P07AtanValue.lo = N3.frac (775581646781) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G036082P07AtanValue.hi = N3.frac (387790823391) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269156825527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830354802249 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830354802249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692710808886438477146997391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (794477563195495944403 : Int) * (-830354802249 : Int) * (692710808886438477146997391360000 : Int) = (-659698259878463435442234563362347 : Int) * 630016810543055250625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (-659698259878463435442234563362347) (692710808886438477146997391360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (775581646781 : Int) * (4329442555540240482168733696 : Int) = (1243159570400767338078046875 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.lo) = N3.frac (1243159570400767338078046875) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692710808886438477146997391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692710808886438477146997391360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-659698259878463435442234563362347 : Int) * 4329442555540240482168733696 + (1243159570400767338078046875 : Int) * 692710808886438477146997391360000) * (692710808886438477146997391360000 : Int) = (-460792728614340661349747063362347 : Int) * 692710808886438477146997391360000 * 4329442555540240482168733696 := rfl
  have hBridge57 : ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.lo)) = N3.frac (-460792728614340661349747063362347) (692710808886438477146997391360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((538313651057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660709604495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1660709604495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630016810543055250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (277084323554575390858798956544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (794477563195495944403 : Int) * (-1660709604495 : Int) * (277084323554575390858798956544000 : Int) = (-263879303950908687638976527778297 : Int) * 630016810543055250625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (-263879303950908687638976527778297) (277084323554575390858798956544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (387790823391 : Int) * (2164721277770120241084366848 : Int) = (621579785201185105983515625 : Int) * 1008026896868888401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.hi) = N3.frac (621579785201185105983515625) (2164721277770120241084366848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (277084323554575390858798956544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (277084323554575390858798956544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-263879303950908687638976527778297 : Int) * 2164721277770120241084366848 + (621579785201185105983515625 : Int) * 277084323554575390858798956544000) * (277084323554575390858798956544000 : Int) = (-184317091445156994073086527778297 : Int) * 277084323554575390858798956544000 * 2164721277770120241084366848 := rfl
  have hBridge77 : ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.hi)) = N3.frac (-184317091445156994073086527778297) (277084323554575390858798956544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692710808886438477146997391360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-731397513373 : Int) * 692710808886438477146997391360000 ≤ (-460792728614340661349747063362347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42219829818016550611752979529728 rfl
  have hInt80 : (-460792728614340661349747063362347 : Int) * 1099511627776 < ((-731397513373 : Int)+1) * 692710808886438477146997391360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650490979068421926535244411830271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.lo))) = N3.frac (-731397513373) 1099511627776 := root129_rdn_cert (-731397513373 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (277084323554575390858798956544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-731397513370 : Int)-1) * 277084323554575390858798956544000 < (-184317091445156994073086527778297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99633898705408521879912634646527 rfl
  have hInt84 : (-184317091445156994073086527778297 : Int) * 1099511627776 ≤ (-731397513370 : Int) * 277084323554575390858798956544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177450424849166868978886321897472 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.hi))) = N3.frac (-731397513370) 1099511627776 := root129_rup_cert (-731397513370 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P07.g.lo = N3.frac (-731397513373) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-731397513373 : Int) * 1099511627776 = (-731397513373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.lo))) = q11EdgeS002G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P07.g.hi = N3.frac (-365698756685) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-731397513370 : Int) * 549755813888 = (-365698756685 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P07AtanValue.hi))) = q11EdgeS002G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P07.l.lo = N3.frac (269156825527) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269156825527 : Int) * 1099511627776 = (269156825527 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.lo) = q11EdgeS002G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P07.l.hi = N3.frac (538313651057) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (538313651057 : Int) * 2199023255552 = (538313651057 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P07LogValue.hi) = q11EdgeS002G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P07.a.lo = N3.frac (775581646781) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (775581646781 : Int) * 549755813888 = (775581646781 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G036082P07AtanValue.lo = q11EdgeS002G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P07.a.hi = N3.frac (387790823391) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (387790823391 : Int) * 274877906944 = (387790823391 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G036082P07AtanValue.hi = q11EdgeS002G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P07_exact : edge (q11EdgeS002G036082X - pinnedEdge 7) q11EdgeS002G036082Y = q11EdgeS002G036082P07 := by
  rw [q11EdgeS002G036082P07U_exact]
  exact q11EdgeS002G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
