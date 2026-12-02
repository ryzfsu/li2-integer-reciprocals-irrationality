/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082P06U : Rat := ((280287885506439046089 : Rat) / 200862558245140805000)
def q11EdgeS002G005082P06LogArgument : Rat := ((79465967100339262575987170933536266195921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082P06AtanArgument : Rat := ((93429295168813015363 : Rat) / 10025901670000000000)
theorem q11EdgeS002G005082P06U_exact : q11EdgeS002G005082X - pinnedEdge 6 = q11EdgeS002G005082P06U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (32 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (280287885506439046089 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 6) = N3.frac (280287885506439046089) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P06U = N3.frac (280287885506439046089) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280287885506439046089 : Int) * 200862558245140805000 = (280287885506439046089 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 6) = q11EdgeS002G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P06LogArgument_exact : q11EdgeS002G005082P06U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P06LogArgument := by
  have hBridge1 : q11EdgeS002G005082P06U = N3.frac (280287885506439046089) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280287885506439046089 : Int) * (280287885506439046089 : Int) * (40345767304782582385052394276048025000000 : Int) = (78561298761670683475887170933536266195921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082P06U * q11EdgeS002G005082P06U) = N3.frac (78561298761670683475887170933536266195921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06U ^ 2) = (q11EdgeS002G005082P06U * q11EdgeS002G005082P06U) := pow_two q11EdgeS002G005082P06U
  have hBridge8 : (q11EdgeS002G005082P06U ^ 2) = N3.frac (78561298761670683475887170933536266195921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78561298761670683475887170933536266195921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P06U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P06LogArgument = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 = (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P06U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P06AtanArgument_exact : q11EdgeS002G005082P06U / q11EdgeS002G005082Y = q11EdgeS002G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P06U = N3.frac (280287885506439046089) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280287885506439046089 : Int) * 40172511649028161 * (10025901670000000000 : Int) = (93429295168813015363 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P06U / q11EdgeS002G005082Y) = N3.frac (93429295168813015363) (10025901670000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P06AtanArgument = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hInt10 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93429295168813015363 : Int) * 10025901670000000000 = (93429295168813015363 : Int) * 10025901670000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P06U / q11EdgeS002G005082Y) = q11EdgeS002G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P06LogK : Int := 1
def q11EdgeS002G005082P06LogDown : Rat := ((33837872237 : Rat) / 34359738368)
def q11EdgeS002G005082P06LogUp : Rat := ((1082811911585 : Rat) / 1099511627776)
def q11EdgeS002G005082P06LogY : Rat := ((-521866131 : Rat) / 68197610605)
theorem q11EdgeS002G005082P06LogK_exact : logRed q11EdgeS002G005082P06LogArgument = q11EdgeS002G005082P06LogK := by
  have hBridge1 : q11EdgeS002G005082P06LogArgument = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14672586569850187681158842080512865477519 : Int) * 79465967100339262575987170933536266195921 + (28899469746814819674216602256470381097331 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P06LogArgument.num = (79465967100339262575987170933536266195921 : Int) ∧ q11EdgeS002G005082P06LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-14672586569850187681158842080512865477519) (28899469746814819674216602256470381097331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79465967100339262575987170933536266195921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79465967100339262575987170933536266195921 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79465967100339262575987170933536266195921 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79465967100339262575987170933536266195921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P06LogArgument / pow2z (1 : Int)) = N3.frac (79465967100339262575987170933536266195921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80691534609565164770104788552096050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80691534609565164770104788552096049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79465967100339262575987170933536266195921 : Int) * 3 ≤ (4 : Int) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84368237137242871352457641407775401412237 rfl
  have hBridge42 : (q11EdgeS002G005082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80691534609565164770104788552096050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80691534609565164770104788552096049999999 rfl
  have hInt45 : (2 : Int) * 80691534609565164770104788552096050000000 ≤ (79465967100339262575987170933536266195921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77014832081887458187751935696416698587763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79465967100339262575987170933536266195921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G005082P06LogDown_exact : rdn (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK) = q11EdgeS002G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogArgument = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79465967100339262575987170933536266195921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK) = N3.frac (79465967100339262575987170933536266195921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80691534609565164770104788552096050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082811911584 : Int) * 80691534609565164770104788552096050000000 ≤ (79465967100339262575987170933536266195921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58334161034035215138370082530698841501696 rfl
  have hInt18 : (79465967100339262575987170933536266195921 : Int) * 1099511627776 < ((1082811911584 : Int)+1) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22357373575529949631734706021397208498303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK)) = N3.frac (1082811911584) 1099511627776 := root129_rdn_cert (1082811911584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P06LogDown = N3.frac (33837872237) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082811911584 : Int) * 34359738368 = (33837872237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK)) = q11EdgeS002G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P06LogUp_exact : rup (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK) = q11EdgeS002G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogArgument = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79465967100339262575987170933536266195921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (79465967100339262575987170933536266195921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK) = N3.frac (79465967100339262575987170933536266195921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80691534609565164770104788552096050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082811911585 : Int)-1) * 80691534609565164770104788552096050000000 < (79465967100339262575987170933536266195921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58334161034035215138370082530698841501695 rfl
  have hInt18 : (79465967100339262575987170933536266195921 : Int) * 1099511627776 ≤ (1082811911585 : Int) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22357373575529949631734706021397208498304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK)) = N3.frac (1082811911585) 1099511627776 := root129_rup_cert (1082811911585 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P06LogUp = N3.frac (1082811911585) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082811911585 : Int) * 1099511627776 = (1082811911585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P06LogArgument / pow2z q11EdgeS002G005082P06LogK)) = q11EdgeS002G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P06LogY_exact : logCoordinate q11EdgeS002G005082P06LogDown = q11EdgeS002G005082P06LogY := by
  have hBridge1 : q11EdgeS002G005082P06LogDown = N3.frac (33837872237) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((33837872237 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-521866131 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P06LogDown - (1 : Rat)) = N3.frac (-521866131) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((33837872237 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (68197610605 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P06LogDown + (1 : Rat)) = N3.frac (68197610605) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-521866131 : Int) * 34359738368 * (68197610605 : Int) = (-521866131 : Int) * 34359738368 * (68197610605 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P06LogDown - (1 : Rat)) / (q11EdgeS002G005082P06LogDown + (1 : Rat))) = N3.frac (-521866131) (68197610605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P06LogDown = ((q11EdgeS002G005082P06LogDown - (1 : Rat)) / (q11EdgeS002G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P06LogDown = N3.frac (-521866131) (68197610605) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt23 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-521866131 : Int) * 68197610605 = (-521866131 : Int) * 68197610605 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P06LogDown = q11EdgeS002G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P06LogH0 : Rat := ((167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932 : Rat) / 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125)
def q11EdgeS002G005082P06LogH1 : Rat := ((36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661 : Rat) / 108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375)
def q11EdgeS002G005082P06LogH2 : Rat := ((1549365350456783226545622514384366033294174524482073990492376717792 : Rat) / 7746502728171743544282949956495280608428133976968911032790179953125)
def q11EdgeS002G005082P06LogH3 : Rat := ((237951858237974238650411389162625825184500647 : Rat) / 1665587145785243133507224077858845785606148125)
def q11EdgeS002G005082P06LogH4 : Rat := ((51162506112871457308724 : Rat) / 460440495130889638136475)
def q11EdgeS002G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P06LogP1 : Rat := ((272344258684909161 : Rat) / 4650914092231208466025)
def q11EdgeS002G005082P06LogP2 : Rat := ((74171395238632718968995634821723921 : Rat) / 21631001893314845889704208803361633579300625)
def q11EdgeS002G005082P06LogP3 : Rat := ((20200153651890828865224971506964948804004933305740281 : Rat) / 100603931534697968107570778655782865044521220480115727698573765625)
def q11EdgeS002G005082P06LogP4 : Rat := ((5501395871645468374092310529811328125118979731250296279952030343614241 : Rat) / 467900242908590447521489147605429156249816319446432588461899826262481531430464125390625)
def q11EdgeS002G005082P06LogP5 : Rat := ((1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801 : Rat) / 2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625)
def q11EdgeS002G005082P06LogP6 : Rat := ((408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961 : Rat) / 10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625)
theorem q11EdgeS002G005082P06LogH6_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 6 0 = q11EdgeS002G005082P06LogH6 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P06LogH5_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 5 1 = q11EdgeS002G005082P06LogH5 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4650914092231208466025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH6)) = q11EdgeS002G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 5 0 q11EdgeS002G005082P06LogH6 q11EdgeS002G005082P06LogH5 q11EdgeS002G005082P06LogH6_exact hBridge32
theorem q11EdgeS002G005082P06LogH4_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 4 2 = q11EdgeS002G005082P06LogH4 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH4 = N3.frac (51162506112871457308724) (460440495130889638136475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51160055014543293126275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (1 : Int) * (51160055014543293126275 : Int) = (272344258684909161 : Int) * 4650914092231208466025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH5) = N3.frac (272344258684909161) (51160055014543293126275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51160055014543293126275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (460440495130889638136475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51160055014543293126275 + (272344258684909161 : Int) * 9) * (460440495130889638136475 : Int) = (51162506112871457308724 : Int) * 9 * 51160055014543293126275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH5)) = N3.frac (51162506112871457308724) (460440495130889638136475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460440495130889638136475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (460440495130889638136475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51162506112871457308724 : Int) * 460440495130889638136475 = (51162506112871457308724 : Int) * 460440495130889638136475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH5)) = q11EdgeS002G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 4 1 q11EdgeS002G005082P06LogH5 q11EdgeS002G005082P06LogH4 q11EdgeS002G005082P06LogH5_exact hBridge32
theorem q11EdgeS002G005082P06LogH3_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 3 3 = q11EdgeS002G005082P06LogH3 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH3 = N3.frac (237951858237974238650411389162625825184500647) (1665587145785243133507224077858845785606148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH4 = N3.frac (51162506112871457308724) (460440495130889638136475) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (460440495130889638136475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237941020826463304786746296836977969372306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (51162506112871457308724 : Int) * (237941020826463304786746296836977969372306875 : Int) = (1548201644419123380727475092550830313396 : Int) * 4650914092231208466025 * 460440495130889638136475 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH4) = N3.frac (1548201644419123380727475092550830313396) (237941020826463304786746296836977969372306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237941020826463304786746296836977969372306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1665587145785243133507224077858845785606148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237941020826463304786746296836977969372306875 + (1548201644419123380727475092550830313396 : Int) * 7) * (1665587145785243133507224077858845785606148125 : Int) = (237951858237974238650411389162625825184500647 : Int) * 7 * 237941020826463304786746296836977969372306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH4)) = N3.frac (237951858237974238650411389162625825184500647) (1665587145785243133507224077858845785606148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1665587145785243133507224077858845785606148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1665587145785243133507224077858845785606148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237951858237974238650411389162625825184500647 : Int) * 1665587145785243133507224077858845785606148125 = (237951858237974238650411389162625825184500647 : Int) * 1665587145785243133507224077858845785606148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH4)) = q11EdgeS002G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 3 2 q11EdgeS002G005082P06LogH4 q11EdgeS002G005082P06LogH3 q11EdgeS002G005082P06LogH4_exact hBridge32
theorem q11EdgeS002G005082P06LogH2_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 2 4 = q11EdgeS002G005082P06LogH2 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH2 = N3.frac (1549365350456783226545622514384366033294174524482073990492376717792) (7746502728171743544282949956495280608428133976968911032790179953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH3 = N3.frac (237951858237974238650411389162625825184500647) (1665587145785243133507224077858845785606148125) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1665587145785243133507224077858845785606148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (237951858237974238650411389162625825184500647 : Int) * (7746502728171743544282949956495280608428133976968911032790179953125 : Int) = (64804822434517689032523085309911608547729088291783934340727167 : Int) * 4650914092231208466025 * 1665587145785243133507224077858845785606148125 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH3) = N3.frac (64804822434517689032523085309911608547729088291783934340727167) (7746502728171743544282949956495280608428133976968911032790179953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7746502728171743544282949956495280608428133976968911032790179953125 + (64804822434517689032523085309911608547729088291783934340727167 : Int) * 5) * (7746502728171743544282949956495280608428133976968911032790179953125 : Int) = (1549365350456783226545622514384366033294174524482073990492376717792 : Int) * 5 * 7746502728171743544282949956495280608428133976968911032790179953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH3)) = N3.frac (1549365350456783226545622514384366033294174524482073990492376717792) (7746502728171743544282949956495280608428133976968911032790179953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1549365350456783226545622514384366033294174524482073990492376717792 : Int) * 7746502728171743544282949956495280608428133976968911032790179953125 = (1549365350456783226545622514384366033294174524482073990492376717792 : Int) * 7746502728171743544282949956495280608428133976968911032790179953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH3)) = q11EdgeS002G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 2 3 q11EdgeS002G005082P06LogH3 q11EdgeS002G005082P06LogH2 q11EdgeS002G005082P06LogH3_exact hBridge32
theorem q11EdgeS002G005082P06LogH1_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 1 5 = q11EdgeS002G005082P06LogH1 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH1 = N3.frac (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661) (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH2 = N3.frac (1549365350456783226545622514384366033294174524482073990492376717792) (7746502728171743544282949956495280608428133976968911032790179953125) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7746502728171743544282949956495280608428133976968911032790179953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (1549365350456783226545622514384366033294174524482073990492376717792 : Int) * (36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125 : Int) = (421960757802237111164239833280339738687611827972984414992336648231593353014852492512 : Int) * 4650914092231208466025 * 7746502728171743544282949956495280608428133976968911032790179953125 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH2) = N3.frac (421960757802237111164239833280339738687611827972984414992336648231593353014852492512) (36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125 + (421960757802237111164239833280339738687611827972984414992336648231593353014852492512 : Int) * 3) * (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 : Int) = (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661 : Int) * 3 * 36028318703961464459154664365618045031235856597375309311566286622211077920145737655078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH2)) = N3.frac (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661) (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661 : Int) * 108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 = (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661 : Int) * 108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH2)) = q11EdgeS002G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 1 4 q11EdgeS002G005082P06LogH2 q11EdgeS002G005082P06LogH1 q11EdgeS002G005082P06LogH2_exact hBridge32
theorem q11EdgeS002G005082P06LogH0_exact : hsum (q11EdgeS002G005082P06LogY ^ 2) 0 6 = q11EdgeS002G005082P06LogH0 := by
  have hBridge1 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt2 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge6 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge8 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P06LogH0 = N3.frac (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932) (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P06LogH1 = N3.frac (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661) (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375) := rfl
  have hInt19 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (272344258684909161 : Int) * (36029584586234871170488157085117886050451919432859228264811263632155772700204782212555661 : Int) * (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) = (3270816834954455184262948800485335049514391827842151716610620321967072418034516920378010564044586480436807 : Int) * 4650914092231208466025 * 108084956111884393377463993096854135093707569792125927934698859866633233760437212965234375 := rfl
  have hBridge23 : ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH1) = N3.frac (3270816834954455184262948800485335049514391827842151716610620321967072418034516920378010564044586480436807) (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 + (3270816834954455184262948800485335049514391827842151716610620321967072418034516920378010564044586480436807 : Int) * 1) * (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) = (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932 : Int) * 1 * 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH1)) = N3.frac (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932) (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932 : Int) * 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 = (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932 : Int) * 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P06LogY ^ 2) * q11EdgeS002G005082P06LogH1)) = q11EdgeS002G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 0 5 q11EdgeS002G005082P06LogH1 q11EdgeS002G005082P06LogH0 q11EdgeS002G005082P06LogH1_exact hBridge32
theorem q11EdgeS002G005082P06LogP0_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P06LogP0 := by
  have hBridge1 : q11EdgeS002G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P06LogP1_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P06LogP1 := by
  have hBridge1 : q11EdgeS002G005082P06LogP1 = N3.frac (272344258684909161) (4650914092231208466025) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (272344258684909161 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 1 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP0 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272344258684909161 : Int) * 4650914092231208466025 = (272344258684909161 : Int) * 4650914092231208466025 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP0 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 0 q11EdgeS002G005082P06LogP0 q11EdgeS002G005082P06LogP1 q11EdgeS002G005082P06LogP0_exact hBridge19
theorem q11EdgeS002G005082P06LogP2_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P06LogP2 := by
  have hBridge1 : q11EdgeS002G005082P06LogP2 = N3.frac (74171395238632718968995634821723921) (21631001893314845889704208803361633579300625) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP1 = N3.frac (272344258684909161) (4650914092231208466025) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21631001893314845889704208803361633579300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (272344258684909161 : Int) * (272344258684909161 : Int) * (21631001893314845889704208803361633579300625 : Int) = (74171395238632718968995634821723921 : Int) * 4650914092231208466025 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP1 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (74171395238632718968995634821723921) (21631001893314845889704208803361633579300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21631001893314845889704208803361633579300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21631001893314845889704208803361633579300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74171395238632718968995634821723921 : Int) * 21631001893314845889704208803361633579300625 = (74171395238632718968995634821723921 : Int) * 21631001893314845889704208803361633579300625 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP1 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 1 q11EdgeS002G005082P06LogP1 q11EdgeS002G005082P06LogP2 q11EdgeS002G005082P06LogP1_exact hBridge19
theorem q11EdgeS002G005082P06LogP3_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P06LogP3 := by
  have hBridge1 : q11EdgeS002G005082P06LogP3 = N3.frac (20200153651890828865224971506964948804004933305740281) (100603931534697968107570778655782865044521220480115727698573765625) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP2 = N3.frac (74171395238632718968995634821723921) (21631001893314845889704208803361633579300625) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (21631001893314845889704208803361633579300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100603931534697968107570778655782865044521220480115727698573765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74171395238632718968995634821723921 : Int) * (272344258684909161 : Int) * (100603931534697968107570778655782865044521220480115727698573765625 : Int) = (20200153651890828865224971506964948804004933305740281 : Int) * 21631001893314845889704208803361633579300625 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP2 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (20200153651890828865224971506964948804004933305740281) (100603931534697968107570778655782865044521220480115727698573765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100603931534697968107570778655782865044521220480115727698573765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100603931534697968107570778655782865044521220480115727698573765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20200153651890828865224971506964948804004933305740281 : Int) * 100603931534697968107570778655782865044521220480115727698573765625 = (20200153651890828865224971506964948804004933305740281 : Int) * 100603931534697968107570778655782865044521220480115727698573765625 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP2 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 2 q11EdgeS002G005082P06LogP2 q11EdgeS002G005082P06LogP3 q11EdgeS002G005082P06LogP2_exact hBridge19
theorem q11EdgeS002G005082P06LogP4_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P06LogP4 := by
  have hBridge1 : q11EdgeS002G005082P06LogP4 = N3.frac (5501395871645468374092310529811328125118979731250296279952030343614241) (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP3 = N3.frac (20200153651890828865224971506964948804004933305740281) (100603931534697968107570778655782865044521220480115727698573765625) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (100603931534697968107570778655782865044521220480115727698573765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20200153651890828865224971506964948804004933305740281 : Int) * (272344258684909161 : Int) * (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 : Int) = (5501395871645468374092310529811328125118979731250296279952030343614241 : Int) * 100603931534697968107570778655782865044521220480115727698573765625 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP3 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (5501395871645468374092310529811328125118979731250296279952030343614241) (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5501395871645468374092310529811328125118979731250296279952030343614241 : Int) * 467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 = (5501395871645468374092310529811328125118979731250296279952030343614241 : Int) * 467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP3 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 3 q11EdgeS002G005082P06LogP3 q11EdgeS002G005082P06LogP4 q11EdgeS002G005082P06LogP3_exact hBridge19
theorem q11EdgeS002G005082P06LogP5_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P06LogP5 := by
  have hBridge1 : q11EdgeS002G005082P06LogP5 = N3.frac (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801) (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP4 = N3.frac (5501395871645468374092310529811328125118979731250296279952030343614241) (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5501395871645468374092310529811328125118979731250296279952030343614241 : Int) * (272344258684909161 : Int) * (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 : Int) = (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801 : Int) * 467900242908590447521489147605429156249816319446432588461899826262481531430464125390625 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP4 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801) (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801 : Int) * 2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 = (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801 : Int) * 2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP4 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 4 q11EdgeS002G005082P06LogP4 q11EdgeS002G005082P06LogP5 q11EdgeS002G005082P06LogP4_exact hBridge19
theorem q11EdgeS002G005082P06LogP6_exact : (q11EdgeS002G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P06LogP6 := by
  have hBridge1 : q11EdgeS002G005082P06LogP6 = N3.frac (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961) (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625) := rfl
  have hBridge2 : q11EdgeS002G005082P06LogP5 = N3.frac (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801) (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625) := rfl
  have hBridge3 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hInt4 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge8 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge10 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge9.trans hBridge8
  have hInt11 : (2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1498273580395504754182198168298651579754601931095344785550341885628471726269549510961801 : Int) * (272344258684909161 : Int) * (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 : Int) = (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961 : Int) * 2176163833501968877649900431089570287551476669703317037712707562993373018407048882771643251572859660166015625 * 4650914092231208466025 := rfl
  have hBridge15 : (q11EdgeS002G005082P06LogP5 * (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961) (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961 : Int) * 10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 = (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961 : Int) * 10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 := rfl
  have hBridge19 : (q11EdgeS002G005082P06LogP5 * (q11EdgeS002G005082P06LogY ^ 2)) = q11EdgeS002G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06LogY ^ 2) 5 q11EdgeS002G005082P06LogP5 q11EdgeS002G005082P06LogP6 q11EdgeS002G005082P06LogP5_exact hBridge19
def q11EdgeS002G005082P06LogPositive : QI := ⟨((745295549485 : Rat) / 1099511627776), ((745295549487 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P06LogPositive_exact : logPos q11EdgeS002G005082P06LogArgument q11EdgeS002G005082P06LogK = q11EdgeS002G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P06LogArgument q11EdgeS002G005082P06LogK q11EdgeS002G005082P06LogDown q11EdgeS002G005082P06LogUp q11EdgeS002G005082P06LogY q11EdgeS002G005082P06LogH0 q11EdgeS002G005082P06LogP6 q11EdgeS002G005082P06LogPositive
    q11EdgeS002G005082P06LogDown_exact q11EdgeS002G005082P06LogUp_exact q11EdgeS002G005082P06LogY_exact q11EdgeS002G005082P06LogH0_exact q11EdgeS002G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06LogDown = N3.frac (33837872237) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G005082P06LogUp = N3.frac (1082811911585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P06LogY = N3.frac (-521866131) (68197610605) := rfl
  have hBridge7 : q11EdgeS002G005082P06LogH0 = N3.frac (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932) (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125) := rfl
  have hBridge8 : q11EdgeS002G005082P06LogP6 = N3.frac (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961) (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (33837872237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33837872236 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (68197610605 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68197610604 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-521866131 : Int) * 1 < (0 : Int) * 68197610605 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521866130 rfl
  have hBridge16 : q11EdgeS002G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P06LogY) = N3.frac (521866131) (68197610605) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-521866131) (68197610605))
  have hInt18 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-521866131 : Int) * (167567885996486558034226596142697397476513217958983254055595092970811689489760798490336908381674238419263639932 : Int) * (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) = (-87448004344835519634828799306289014724837116426614307487783470071262792323594832023622763263645806106232671640289943092 : Int) * 68197610605 * 167564615179651603579042333193896912141463703567155411903878482350489722417342763973416530371110193832783203125 := rfl
  have hBridge22 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0) = N3.frac (-87448004344835519634828799306289014724837116426614307487783470071262792323594832023622763263645806106232671640289943092) (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-87448004344835519634828799306289014724837116426614307487783470071262792323594832023622763263645806106232671640289943092 : Int) * (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) = (-174896008689671039269657598612578029449674232853228614975566940142525584647189664047245526527291612212465343280579886184 : Int) * 1 * 11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) = N3.frac (-174896008689671039269657598612578029449674232853228614975566940142525584647189664047245526527291612212465343280579886184) (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (690238317516555195298739025664773329521511633757544065648006240444769222213981348475131452669299371116277707499840586677020986521925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (521866131 : Int) * (408046207559998389710374366312695975473961135930577797390369390564816580113814097308653375089465425958961 : Int) * (690238317516555195298739025664773329521511633757544065648006240444769222213981348475131452669299371116277707499840586677020986521925048828125 : Int) = (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 68197610605 * 10121151040238196264570419485370081750263860784093581743867406576344658464211032873842009477969735844769157180354274769492431640625 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) = N3.frac (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891) (690238317516555195298739025664773329521511633757544065648006240444769222213981348475131452669299371116277707499840586677020986521925048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (68197610605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-521866131 : Int) * (-521866131 : Int) * (4650914092231208466025 : Int) = (272344258684909161 : Int) * 68197610605 * 68197610605 := rfl
  have hBridge37 : (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) = N3.frac (272344258684909161) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P06LogY ^ 2) = (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogY) := pow_two q11EdgeS002G005082P06LogY
  have hBridge39 : (q11EdgeS002G005082P06LogY ^ 2) = N3.frac (272344258684909161) (4650914092231208466025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4650914092231208466025 - (272344258684909161 : Int) * 1) * (4650914092231208466025 : Int) = (4650641747972523556864 : Int) * 1 * 4650914092231208466025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2)) = N3.frac (4650641747972523556864) (4650914092231208466025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (690238317516555195298739025664773329521511633757544065648006240444769222213981348475131452669299371116277707499840586677020986521925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4650914092231208466025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (690197899130153699043967760385966687717982162038517497017085358753974447649824181318336539960889926913973605982787129686300085452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4650641747972523556864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 4650914092231208466025 * (690197899130153699043967760385966687717982162038517497017085358753974447649824181318336539960889926913973605982787129686300085452800000000000 : Int) = (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 690238317516555195298739025664773329521511633757544065648006240444769222213981348475131452669299371116277707499840586677020986521925048828125 * (4650641747972523556864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))) = N3.frac (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891) (690197899130153699043967760385966687717982162038517497017085358753974447649824181318336539960889926913973605982787129686300085452800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (690197899130153699043967760385966687717982162038517497017085358753974447649824181318336539960889926913973605982787129686300085452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * (345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 : Int) = (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 1 * 690197899130153699043967760385966687717982162038517497017085358753974447649824181318336539960889926913973605982787129686300085452800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2)))) = N3.frac (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891) (345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1082811911585 : Int) * 34359738368 - (33837872237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082811911584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33837872237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1082811911584 : Int) = (1 : Int) * 1099511627776 * (33837872237 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) / q11EdgeS002G005082P06LogDown) = N3.frac (1) (1082811911584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-174896008689671039269657598612578029449674232853228614975566940142525584647189664047245526527291612212465343280579886184 : Int) * 345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 - (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625) * (5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000 : Int) = (-81337867956594939137654198238564981540589338026158653677511472730157869593632131919678248794052768965020666675033577959816874503053101685019 : Int) * 11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 * 345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) = N3.frac (-81337867956594939137654198238564981540589338026158653677511472730157869593632131919678248794052768965020666675033577959816874503053101685019) (5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-81337867956594939137654198238564981540589338026158653677511472730157869593632131919678248794052768965020666675033577959816874503053101685019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000) * (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Int) = (175898893368358130680605267328224567453394809895585624401785811134113664668824850219836372603742773752060877674637564823018830025084380758085918038449 : Int) * 5314523823302183482638551754971943495428462647696584727031557262405603246903646196151191357698852437237596766067460898584510657986560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogK : Rat) * L2.lo)) = N3.frac (175898893368358130680605267328224567453394809895585624401785811134113664668824850219836372603742773752060877674637564823018830025084380758085918038449) (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-174896008689671039269657598612578029449674232853228614975566940142525584647189664047245526527291612212465343280579886184 : Int) * 345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 + (212945495608559310004383281109183384899866989252455719718613970514888733388647702615724449678031100703469941849891 : Int) * 11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625) * (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) = (-406689339782974695688270958399218583984812949455767977573316089071273003089979822931839784677398902973357130553602639382294864180894463541881 : Int) * 11427506377198552180447353377968047576735438330614014248539086428577063220472481116273483109719129140554221370103369140625 * 345098949565076849521983880192983343858991081019258748508542679376987223824912090659168269980444963456986802991393564843150042726400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) = N3.frac (-406689339782974695688270958399218583984812949455767977573316089071273003089979822931839784677398902973357130553602639382294864180894463541881) (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082811911584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-406689339782974695688270958399218583984812949455767977573316089071273003089979822931839784677398902973357130553602639382294864180894463541881 : Int) * 1082811911584 + (1 : Int) * 26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000) * (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) = (-406689339758434312605821347542433147280749003818242598536210075672896307095751859758012912646212811299231110851462155332625722881694463541881 : Int) * 26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 * 1082811911584 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) / q11EdgeS002G005082P06LogDown)) = N3.frac (-406689339758434312605821347542433147280749003818242598536210075672896307095751859758012912646212811299231110851462155332625722881694463541881) (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-406689339758434312605821347542433147280749003818242598536210075672896307095751859758012912646212811299231110851462155332625722881694463541881 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000) * (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Int) = (175898893368597782859404312863057601416631044710892366465540592395992336197219055162730965841619426725758418488233267915329832305005360732462251566671 : Int) * 26572619116510917413192758774859717477142313238482923635157786312028016234518230980755956788494262186187983830337304492922553289932800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) / q11EdgeS002G005082P06LogDown)) + ((q11EdgeS002G005082P06LogK : Rat) * L2.hi)) = N3.frac (175898893368597782859404312863057601416631044710892366465540592395992336197219055162730965841619426725758418488233267915329832305005360732462251566671) (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745295549485 : Int) * 259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 ≤ (175898893368358130680605267328224567453394809895585624401785811134113664668824850219836372603742773752060877674637564823018830025084380758085918038449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194216346268621700435506846347061564439324646325910178682983909003082754253036218649313697494582623879994295463744438678997677156020616518380944359424 rfl
  have hInt115 : (175898893368358130680605267328224567453394809895585624401785811134113664668824850219836372603742773752060877674637564823018830025084380758085918038449 : Int) * 1099511627776 < ((745295549485 : Int)+1) * 259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65281887291055227427703688563677864048393256393649622441603847950315841787180880772131193018056655281997734129393300509699132315979383481619055640575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogK : Rat) * L2.lo))) = N3.frac (745295549485) 1099511627776 := root129_rdn_cert (745295549485 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745295549487 : Int)-1) * 259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 < (175898893368597782859404312863057601416631044710892366465540592395992336197219055162730965841619426725758418488233267915329832305005360732462251566671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198218469920348325371709992730887218554885430872739493309437620050822238380198455395029895998797358162809164456673605920264759963641864544437399453695 rfl
  have hInt119 : (175898893368597782859404312863057601416631044710892366465540592395992336197219055162730965841619426725758418488233267915329832305005360732462251566671 : Int) * 1099511627776 ≤ (745295549487 : Int) * 259498233559676927863210534910739428487717902719559801124587756953398596040217099421444890512639279161992029593137739188696809472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61279763639328602491500542179852209932832471846820307815150136902576357660018644026414994513841920999182865136464133268432049508358135455562600546304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) / q11EdgeS002G005082P06LogDown)) + ((q11EdgeS002G005082P06LogK : Rat) * L2.hi))) = N3.frac (745295549487) 1099511627776 := root129_rup_cert (745295549487 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P06LogPositive.lo = N3.frac (745295549485) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082P06LogPositive.hi = N3.frac (745295549487) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745295549485 : Int) * 1099511627776 = (745295549485 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogK : Rat) * L2.lo))) = q11EdgeS002G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745295549487 : Int) * 1099511627776 = (745295549487 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P06LogY * q11EdgeS002G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P06LogY) * q11EdgeS002G005082P06LogP6) / ((1 : Rat) - (q11EdgeS002G005082P06LogY ^ 2))))) + ((q11EdgeS002G005082P06LogUp - q11EdgeS002G005082P06LogDown) / q11EdgeS002G005082P06LogDown)) + ((q11EdgeS002G005082P06LogK : Rat) * L2.hi))) = q11EdgeS002G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P06LogValue : QI := ⟨((745295549485 : Rat) / 1099511627776), ((745295549487 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P06LogValue_exact : logI q11EdgeS002G005082P06LogArgument = q11EdgeS002G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P06LogArgument q11EdgeS002G005082P06LogK q11EdgeS002G005082P06LogPositive q11EdgeS002G005082P06LogValue q11EdgeS002G005082P06LogK_exact q11EdgeS002G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06LogArgument = N3.frac (79465967100339262575987170933536266195921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (79465967100339262575987170933536266195921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79465967100339262575987170933536266195920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P06LogPositive.lo = N3.frac (745295549485) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P06LogPositive.hi = N3.frac (745295549487) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P06LogValue.lo = N3.frac (745295549485) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P06LogValue.hi = N3.frac (745295549487) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745295549485 : Int) * 1099511627776 = (745295549485 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P06LogPositive.lo = q11EdgeS002G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745295549487 : Int) * 1099511627776 = (745295549487 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P06LogPositive.hi = q11EdgeS002G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P06AtanMagnitude : Rat := ((93429295168813015363 : Rat) / 10025901670000000000)
def q11EdgeS002G005082P06AtanReduced : Rat := ((10025901670000000000 : Rat) / 93429295168813015363)
def q11EdgeS002G005082P06AtanRatio : Rat := ((10025901670000000000 : Rat) / 93429295168813015363)
def q11EdgeS002G005082P06AtanDown : Rat := ((58994319957 : Rat) / 549755813888)
def q11EdgeS002G005082P06AtanUp : Rat := ((117988639915 : Rat) / 1099511627776)
def q11EdgeS002G005082P06AtanIndex : Nat := 0
theorem q11EdgeS002G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P06AtanArgument = q11EdgeS002G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P06AtanArgument = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (0 : Int) * 10025901670000000000 ≤ (93429295168813015363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93429295168813015363 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P06AtanMagnitude = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93429295168813015363 : Int) * 10025901670000000000 = (93429295168813015363 : Int) * 10025901670000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P06AtanArgument = q11EdgeS002G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P06AtanMagnitude = q11EdgeS002G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P06AtanMagnitude = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (1 : Int) * 10025901670000000000 < (93429295168813015363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83403393498813015362 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10025901670000000000 * (93429295168813015363 : Int) = (10025901670000000000 : Int) * 1 * (93429295168813015363 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P06AtanMagnitude) = N3.frac (10025901670000000000) (93429295168813015363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P06AtanReduced = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hInt14 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10025901670000000000 : Int) * 93429295168813015363 = (10025901670000000000 : Int) * 93429295168813015363 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P06AtanMagnitude) = q11EdgeS002G005082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P06AtanIndex_exact : atIdx q11EdgeS002G005082P06AtanReduced = q11EdgeS002G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P06AtanReduced = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93429295168813015363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93429295168813015362 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10025901670000000000 : Int) * 8 < (1 : Int) * 93429295168813015363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13222081808813015362 rfl
  have hBridge13 : q11EdgeS002G005082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P06AtanIndex]
theorem q11EdgeS002G005082P06AtanRatio_exact : (q11EdgeS002G005082P06AtanReduced - (q11EdgeS002G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P06AtanReduced * ((q11EdgeS002G005082P06AtanIndex : Rat) / 4)) = q11EdgeS002G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P06AtanReduced = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10025901670000000000 : Int) * 1 - (0 : Int) * 93429295168813015363) * (93429295168813015363 : Int) = (10025901670000000000 : Int) * 93429295168813015363 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P06AtanReduced - ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (10025901670000000000) (93429295168813015363) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10025901670000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93429295168813015363 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P06AtanReduced * ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P06AtanReduced * ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10025901670000000000 : Int) * 1 * (93429295168813015363 : Int) = (10025901670000000000 : Int) * 93429295168813015363 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P06AtanReduced - ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P06AtanReduced * ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10025901670000000000) (93429295168813015363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P06AtanRatio = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hInt35 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93429295168813015363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10025901670000000000 : Int) * 93429295168813015363 = (10025901670000000000 : Int) * 93429295168813015363 := rfl
  have hBridge38 : ((q11EdgeS002G005082P06AtanReduced - ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P06AtanReduced * ((q11EdgeS002G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P06AtanDown_exact : rdn q11EdgeS002G005082P06AtanRatio = q11EdgeS002G005082P06AtanDown := by
  have hBridge1 : q11EdgeS002G005082P06AtanRatio = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hInt2 : 0 < (93429295168813015363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117988639914 : Int) * 93429295168813015363 ≤ (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918073458443001218 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 < ((117988639914 : Int)+1) * 93429295168813015363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81511221710370014144 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P06AtanRatio) = N3.frac (117988639914) 1099511627776 := root129_rdn_cert (117988639914 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117988639914 : Int) * 549755813888 = (58994319957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P06AtanRatio) = q11EdgeS002G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P06AtanUp_exact : rup q11EdgeS002G005082P06AtanRatio = q11EdgeS002G005082P06AtanUp := by
  have hBridge1 : q11EdgeS002G005082P06AtanRatio = N3.frac (10025901670000000000) (93429295168813015363) := rfl
  have hInt2 : 0 < (93429295168813015363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117988639915 : Int)-1) * 93429295168813015363 < (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11918073458443001217 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 ≤ (117988639915 : Int) * 93429295168813015363 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81511221710370014145 rfl
  have hBridge5 : (rup q11EdgeS002G005082P06AtanRatio) = N3.frac (117988639915) 1099511627776 := root129_rup_cert (117988639915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P06AtanUp = N3.frac (117988639915) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117988639915 : Int) * 1099511627776 = (117988639915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P06AtanRatio) = q11EdgeS002G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P06AtanH0 : Rat := ((967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G005082P06AtanH1 : Rat := ((3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G005082P06AtanH2 : Rat := ((2108408131682735581589340530831771762624168279678123319137053856010365093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G005082P06AtanH3 : Rat := ((995867873932461049641202022296562228056335186135 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G005082P06AtanH4 : Rat := ((3293223035855530234105343 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P06AtanP1 : Rat := ((3480329787188888481849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082P06AtanP2 : Rat := ((12112695427594253788636245930901220002458801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082P06AtanP3 : Rat := ((42156174699802931861045931321664576751180113563251781968058803049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082P06AtanP4 : Rat := ((146717390521662742625536498872657663078487376622359437634386577750691701280485702357601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082P06AtanP5 : Rat := ((510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082P06AtanP6 : Rat := ((1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082P06AtanH6_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 6 0 = q11EdgeS002G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P06AtanH5_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 5 1 = q11EdgeS002G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3480329787188888481849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH6)) = q11EdgeS002G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 5 0 q11EdgeS002G005082P06AtanH6 q11EdgeS002G005082P06AtanH5 q11EdgeS002G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ddeaf24189c96b7 : q11EdgeS002G005082P06AtanH4 = N3.frac (3293223035855530234105343) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanH4_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 4 2 = q11EdgeS002G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH4 = N3.frac (3293223035855530234105343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ddeaf24189c96b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3480329787188888481849 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3480329787188888481849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH5) = N3.frac (-3480329787188888481849) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3480329787188888481849 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293223035855530234105343 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH5)) = N3.frac (3293223035855530234105343) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293223035855530234105343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293223035855530234105343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH5)) = q11EdgeS002G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 4 1 q11EdgeS002G005082P06AtanH5 q11EdgeS002G005082P06AtanH4 q11EdgeS002G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9380d46b3257ccdd : q11EdgeS002G005082P06AtanH3 = N3.frac (995867873932461049641202022296562228056335186135) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanH3_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 3 3 = q11EdgeS002G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH3 = N3.frac (995867873932461049641202022296562228056335186135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9380d46b3257ccdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH4 = N3.frac (3293223035855530234105343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ddeaf24189c96b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3480329787188888481849 : Int) * (3293223035855530234105343 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1273500247504958089118757170840335422445491023 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH4) = N3.frac (-1273500247504958089118757170840335422445491023) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1273500247504958089118757170840335422445491023 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995867873932461049641202022296562228056335186135 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH4)) = N3.frac (995867873932461049641202022296562228056335186135) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995867873932461049641202022296562228056335186135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995867873932461049641202022296562228056335186135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH4)) = q11EdgeS002G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 3 2 q11EdgeS002G005082P06AtanH4 q11EdgeS002G005082P06AtanH3 q11EdgeS002G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11739ccfebce2564 : q11EdgeS002G005082P06AtanH2 = N3.frac (2108408131682735581589340530831771762624168279678123319137053856010365093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanH2_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 2 4 = q11EdgeS002G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH2 = N3.frac (2108408131682735581589340530831771762624168279678123319137053856010365093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11739ccfebce2564
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH3 = N3.frac (995867873932461049641202022296562228056335186135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9380d46b3257ccdd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3480329787188888481849 : Int) * (995867873932461049641202022296562228056335186135 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3465948625751612988112854949910415346154656750071147970600720983963615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH3) = N3.frac (-3465948625751612988112854949910415346154656750071147970600720983963615) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3465948625751612988112854949910415346154656750071147970600720983963615 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2108408131682735581589340530831771762624168279678123319137053856010365093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH3)) = N3.frac (2108408131682735581589340530831771762624168279678123319137053856010365093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2108408131682735581589340530831771762624168279678123319137053856010365093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2108408131682735581589340530831771762624168279678123319137053856010365093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH3)) = q11EdgeS002G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 2 3 q11EdgeS002G005082P06AtanH3 q11EdgeS002G005082P06AtanH2 q11EdgeS002G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a796aba87e79179c : q11EdgeS002G005082P06AtanH1 = N3.frac (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanH1_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 1 5 = q11EdgeS002G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH1 = N3.frac (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a796aba87e79179c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH2 = N3.frac (2108408131682735581589340530831771762624168279678123319137053856010365093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11739ccfebce2564
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3480329787188888481849 : Int) * (2108408131682735581589340530831771762624168279678123319137053856010365093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7337955624246697089361789052869911758876283295321265306556698422625285645537274497424993696957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH2) = N3.frac (-7337955624246697089361789052869911758876283295321265306556698422625285645537274497424993696957) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7337955624246697089361789052869911758876283295321265306556698422625285645537274497424993696957 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH2)) = N3.frac (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH2)) = q11EdgeS002G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 1 4 q11EdgeS002G005082P06AtanH2 q11EdgeS002G005082P06AtanH1 q11EdgeS002G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b12352003082c229 : q11EdgeS002G005082P06AtanH0 = N3.frac (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanH0_exact : hsum (-q11EdgeS002G005082P06AtanDown ^ 2) 0 6 = q11EdgeS002G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge8 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (-3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P06AtanH0 = N3.frac (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b12352003082c229
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P06AtanH1 = N3.frac (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a796aba87e79179c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3480329787188888481849 : Int) * (3190310386367691087333802745635443249575094748189471033883497947746009277538179628690695344966089 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3701110756017855637056780634202435819389128043896505073434755440096806655025975805123760955008721339631952965199006187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH1) = N3.frac (-3701110756017855637056780634202435819389128043896505073434755440096806655025975805123760955008721339631952965199006187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3701110756017855637056780634202435819389128043896505073434755440096806655025975805123760955008721339631952965199006187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH1)) = N3.frac (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P06AtanDown ^ 2)) * q11EdgeS002G005082P06AtanH1)) = q11EdgeS002G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P06AtanDown ^ 2) 0 5 q11EdgeS002G005082P06AtanH1 q11EdgeS002G005082P06AtanH0 q11EdgeS002G005082P06AtanH1_exact hBridge33
theorem q11EdgeS002G005082P06AtanP0_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0847f6348cf59324 : q11EdgeS002G005082P06AtanP1 = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP1_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP1 = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0847f6348cf59324
  have hBridge2 : q11EdgeS002G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP0 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3480329787188888481849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3480329787188888481849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP0 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 0 q11EdgeS002G005082P06AtanP0 q11EdgeS002G005082P06AtanP1 q11EdgeS002G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cbc5e5f9472602d2 : q11EdgeS002G005082P06AtanP2 = N3.frac (12112695427594253788636245930901220002458801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP2_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP2 = N3.frac (12112695427594253788636245930901220002458801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbc5e5f9472602d2
  have hBridge2 : q11EdgeS002G005082P06AtanP1 = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0847f6348cf59324
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3480329787188888481849 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12112695427594253788636245930901220002458801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP1 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (12112695427594253788636245930901220002458801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12112695427594253788636245930901220002458801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12112695427594253788636245930901220002458801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP1 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 1 q11EdgeS002G005082P06AtanP1 q11EdgeS002G005082P06AtanP2 q11EdgeS002G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1be18e268c484f6 : q11EdgeS002G005082P06AtanP3 = N3.frac (42156174699802931861045931321664576751180113563251781968058803049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP3_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP3 = N3.frac (42156174699802931861045931321664576751180113563251781968058803049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1be18e268c484f6
  have hBridge2 : q11EdgeS002G005082P06AtanP2 = N3.frac (12112695427594253788636245930901220002458801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbc5e5f9472602d2
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12112695427594253788636245930901220002458801 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42156174699802931861045931321664576751180113563251781968058803049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP2 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (42156174699802931861045931321664576751180113563251781968058803049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42156174699802931861045931321664576751180113563251781968058803049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42156174699802931861045931321664576751180113563251781968058803049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP2 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 2 q11EdgeS002G005082P06AtanP2 q11EdgeS002G005082P06AtanP3 q11EdgeS002G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43407f47fbc79f7b : q11EdgeS002G005082P06AtanP4 = N3.frac (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP4_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP4 = N3.frac (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43407f47fbc79f7b
  have hBridge2 : q11EdgeS002G005082P06AtanP3 = N3.frac (42156174699802931861045931321664576751180113563251781968058803049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1be18e268c484f6
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42156174699802931861045931321664576751180113563251781968058803049 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP3 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP3 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 3 q11EdgeS002G005082P06AtanP3 q11EdgeS002G005082P06AtanP4 q11EdgeS002G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a26806463ede4d12 : q11EdgeS002G005082P06AtanP5 = N3.frac (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP5_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP5 = N3.frac (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a26806463ede4d12
  have hBridge2 : q11EdgeS002G005082P06AtanP4 = N3.frac (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43407f47fbc79f7b
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146717390521662742625536498872657663078487376622359437634386577750691701280485702357601 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP4 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP4 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 4 q11EdgeS002G005082P06AtanP4 q11EdgeS002G005082P06AtanP5 q11EdgeS002G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f70e391aa6987db4 : q11EdgeS002G005082P06AtanP6 = N3.frac (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanP6_exact : (q11EdgeS002G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P06AtanP6 = N3.frac (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f70e391aa6987db4
  have hBridge2 : q11EdgeS002G005082P06AtanP5 = N3.frac (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a26806463ede4d12
  have hBridge3 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58994319957 : Int) * (58994319957 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3480329787188888481849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P06AtanDown ^ 2) = (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanDown) := pow_two q11EdgeS002G005082P06AtanDown
  have hBridge10 : (q11EdgeS002G005082P06AtanDown ^ 2) = N3.frac (3480329787188888481849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510624904531167537084253001483925594237064741717076621321032589581880464409891188407288839808664732995684249 : Int) * (3480329787188888481849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P06AtanP5 * (q11EdgeS002G005082P06AtanDown ^ 2)) = N3.frac (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P06AtanP5 * (q11EdgeS002G005082P06AtanDown ^ 2)) = q11EdgeS002G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P06AtanDown ^ 2) 5 q11EdgeS002G005082P06AtanP5 q11EdgeS002G005082P06AtanP6 q11EdgeS002G005082P06AtanP5_exact hBridge19
def q11EdgeS002G005082P06AtanSeries : QI := ⟨((224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Rat) / (5005 * 2 ^ 507)), ((224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G005082P06AtanShifted : QI := ⟨((224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Rat) / (5005 * 2 ^ 507)), ((224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G005082P06AtanPositive : QI := ⟨((58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G005082P06AtanValue : QI := ⟨((402392494957 : Rat) / 274877906944), ((1609569979831 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a52923f97c301889 : q11EdgeS002G005082P06AtanSeries.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_134493c5c0ddebef : q11EdgeS002G005082P06AtanSeries.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanSeries_exact : atser q11EdgeS002G005082P06AtanRatio = q11EdgeS002G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P06AtanRatio q11EdgeS002G005082P06AtanDown q11EdgeS002G005082P06AtanUp q11EdgeS002G005082P06AtanH0 q11EdgeS002G005082P06AtanP6 q11EdgeS002G005082P06AtanSeries
    q11EdgeS002G005082P06AtanDown_exact q11EdgeS002G005082P06AtanUp_exact q11EdgeS002G005082P06AtanH0_exact q11EdgeS002G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06AtanDown = N3.frac (58994319957) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P06AtanUp = N3.frac (117988639915) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P06AtanH0 = N3.frac (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b12352003082c229
  have hBridge7 : q11EdgeS002G005082P06AtanP6 = N3.frac (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f70e391aa6987db4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58994319957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58994319957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (58994319957 : Int) * (967164321923142112153498767433336208337775647580372100824811194040517777794665293660123759565355600049843360715960940053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (57057201458528795327164284582967367942631947683039344589175175185341517405165114181908704684016327521822184369809564294201178537721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) = N3.frac (57057201458528795327164284582967367942631947683039344589175175185341517405165114181908704684016327521822184369809564294201178537721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58994319957 : Int) * (1777143065320304812212935646891978404769452209717717634213772911599304566458312175043691859336302468178780871292806698662571696401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) = N3.frac (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat)) = N3.frac (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57057201458528795327164284582967367942631947683039344589175175185341517405165114181908704684016327521822184369809564294201178537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) - ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat))) = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57057201458528795327164284582967367942631947683039344589175175185341517405165114181908704684016327521822184369809564294201178537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (104841346604869812780456726766996146627703518479707698764588409283028850172332838756716148004202065473067809799239074613452638637932859374757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (224178253124089415894236724689778639080426113099258446669117762848531969667486082560804673260964820204306728218161055208035450569967879046832696115259192357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) + ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat))) = N3.frac (224178253124089415894236724689778639080426113099258446669117762848531969667486082560804673260964820204306728218161055208035450569967879046832696115259192357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117988639915 : Int) * 549755813888 - (58994319957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082P06AtanUp - q11EdgeS002G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((224178253124089415894236724689778639080426113099258446669117762848531969667486082560804673260964820204306728218161055208035450569967879046832696115259192357 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) + ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P06AtanUp - q11EdgeS002G005082P06AtanDown)) = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P06AtanSeries.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a52923f97c301889
  have hBridge52 : q11EdgeS002G005082P06AtanSeries.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_134493c5c0ddebef
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) - ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat))) = q11EdgeS002G005082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanH0) + ((q11EdgeS002G005082P06AtanDown * q11EdgeS002G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P06AtanUp - q11EdgeS002G005082P06AtanDown)) = q11EdgeS002G005082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec1cb95fe8397be2 : q11EdgeS002G005082P06AtanShifted.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb65775f732fda6b : q11EdgeS002G005082P06AtanShifted.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanShifted_exact : atanS q11EdgeS002G005082P06AtanReduced = q11EdgeS002G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P06AtanReduced q11EdgeS002G005082P06AtanRatio q11EdgeS002G005082P06AtanIndex q11EdgeS002G005082P06AtanSeries q11EdgeS002G005082P06AtanShifted
    q11EdgeS002G005082P06AtanIndex_exact q11EdgeS002G005082P06AtanRatio_exact q11EdgeS002G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06AtanSeries.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a52923f97c301889
  have hBridge5 : q11EdgeS002G005082P06AtanSeries.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_134493c5c0ddebef
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P06AtanSeries.lo) = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P06AtanSeries.hi) = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P06AtanShifted.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec1cb95fe8397be2
  have hBridge17 : q11EdgeS002G005082P06AtanShifted.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb65775f732fda6b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P06AtanSeries.lo) = q11EdgeS002G005082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P06AtanSeries.hi) = q11EdgeS002G005082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8f030e8421abcb66 : q11EdgeS002G005082P06AtanPositive.lo = N3.frac (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac82f272bdd8783f : q11EdgeS002G005082P06AtanPositive.hi = N3.frac (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P06AtanPositive_exact : atanP q11EdgeS002G005082P06AtanMagnitude = q11EdgeS002G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P06AtanMagnitude q11EdgeS002G005082P06AtanReduced q11EdgeS002G005082P06AtanShifted q11EdgeS002G005082P06AtanPositive
    q11EdgeS002G005082P06AtanReduced_exact q11EdgeS002G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06AtanMagnitude = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (1 : Int) * 10025901670000000000 < (93429295168813015363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83403393498813015362 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P06AtanShifted.lo = N3.frac (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec1cb95fe8397be2
  have hBridge24 : q11EdgeS002G005082P06AtanShifted.hi = N3.frac (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb65775f732fda6b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (224178253125996685363759617892667420102778993636400992287286486067532223644893917711292091098941154682557799667825964117979620509859446077872105034687656997 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P06AtanShifted.hi) = N3.frac (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (224178253124008688057350974933937687400815526066355114959888387920483236592338150346171976975122148770343492627746792994490036482515520515081487813540629467 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P06AtanShifted.lo) = N3.frac (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P06AtanPositive.lo = N3.frac (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f030e8421abcb66
  have hBridge46 : q11EdgeS002G005082P06AtanPositive.hi = N3.frac (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac82f272bdd8783f
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P06AtanShifted.hi) = q11EdgeS002G005082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P06AtanShifted.lo) = q11EdgeS002G005082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P06AtanValue_exact : atanI q11EdgeS002G005082P06AtanArgument = q11EdgeS002G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P06AtanArgument q11EdgeS002G005082P06AtanMagnitude q11EdgeS002G005082P06AtanPositive q11EdgeS002G005082P06AtanValue
    q11EdgeS002G005082P06AtanMagnitude_exact q11EdgeS002G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06AtanArgument = N3.frac (93429295168813015363) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (0 : Int) * 10025901670000000000 ≤ (93429295168813015363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93429295168813015363 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P06AtanPositive.lo = N3.frac (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f030e8421abcb66
  have hBridge10 : q11EdgeS002G005082P06AtanPositive.hi = N3.frac (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac82f272bdd8783f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1609569979828 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39041145231163288539072833895179713628264415100920582709633413335641032422273299491821665709501160234767876016809544184748225622680620734609541185255091749133473697234944 rfl
  have hInt13 : (58553384429710103993080061345913576007301888061322651044020722714600372196944285193416567470053323995293354755543217730592678517658916192415542354203199207582814316764719 : Int) * 1099511627776 < ((1609569979828 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 957194594325456723173295090714167614031223181417159652094792956646930592876593445655792327830749693308754486262814593086570200102964207362893581797708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P06AtanPositive.lo) = N3.frac (1609569979828) 1099511627776 := root129_rdn_cert (1609569979828 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1609569979831 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 735791071373980645744030267573096954416843360895412773168132577202886329568608617413227164547755165443466115381863296694230640333227235900905971699463023354471207927807 rfl
  have hInt17 : (58553384429748022032724187622958685838920954620292607307215349445498926659114478794555743836868174982659390175003848287074522547160665726683870867106695141516614478881233 : Int) * 1099511627776 ≤ (1609569979831 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39262548754114764616502098718320784287878794921442329588560073715085076685581284320064230872784154762633164387690495481140565182450357706071528795353336976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G005082P06AtanPositive.hi) = N3.frac (1609569979831) 1099511627776 := root129_rup_cert (1609569979831 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P06AtanValue.lo = N3.frac (402392494957) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G005082P06AtanValue.hi = N3.frac (1609569979831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609569979828 : Int) * 274877906944 = (402392494957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P06AtanPositive.lo) = q11EdgeS002G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609569979831 : Int) * 1099511627776 = (1609569979831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P06AtanPositive.hi) = q11EdgeS002G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P06 : EV := ⟨⟨((-386629949177 : Rat) / 549755813888), ((-773259898351 : Rat) / 1099511627776)⟩, ⟨((745295549485 : Rat) / 2199023255552), ((745295549487 : Rat) / 2199023255552)⟩, ⟨((402392494957 : Rat) / 274877906944), ((1609569979831 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082P06AtU_exact : edge q11EdgeS002G005082P06U q11EdgeS002G005082Y = q11EdgeS002G005082P06 := by
  refine q11Edge082_exact q11EdgeS002G005082P06U q11EdgeS002G005082Y q11EdgeS002G005082P06LogArgument q11EdgeS002G005082P06AtanArgument q11EdgeS002G005082P06LogValue q11EdgeS002G005082P06AtanValue q11EdgeS002G005082P06
    q11EdgeS002G005082P06LogArgument_exact q11EdgeS002G005082P06AtanArgument_exact q11EdgeS002G005082P06LogValue_exact q11EdgeS002G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P06U = N3.frac (280287885506439046089) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (280287885506439046089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280287885506439046089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P06LogValue.lo = N3.frac (745295549485) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P06LogValue.hi = N3.frac (745295549487) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (745295549485 : Int) * (2199023255552 : Int) = (745295549485 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) = N3.frac (745295549485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745295549487 : Int) * (2199023255552 : Int) = (745295549487 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) = N3.frac (745295549487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P06AtanValue.lo = N3.frac (402392494957) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G005082P06AtanValue.hi = N3.frac (1609569979831) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((745295549485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453727706067 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1453727706067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280287885506439046089 : Int) * (-1453727706067 : Int) * (33977033596210211776595230720000 : Int) = (-31343251141203505463747819840151 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-31343251141203505463747819840151) (33977033596210211776595230720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (402392494957 : Int) * (86269811865377490839011328 : Int) = (18911004314928997866515625 : Int) * 40172511649028161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.lo) = N3.frac (18911004314928997866515625) (86269811865377490839011328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31343251141203505463747819840151 : Int) * 86269811865377490839011328 + (18911004314928997866515625 : Int) * 33977033596210211776595230720000) * (441701436750732753095737999360000 : Int) = (-310637922743209101952161657921963 : Int) * 33977033596210211776595230720000 * 86269811865377490839011328 := rfl
  have hBridge57 : ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.lo)) = N3.frac (-310637922743209101952161657921963) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745295549487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453727706065 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1453727706065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280287885506439046089 : Int) * (-1453727706065 : Int) * (88340287350146550619147599872000 : Int) = (-81492452967016999051541755965957 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-81492452967016999051541755965957) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1609569979831 : Int) * (345079247461509963356045312 : Int) = (75644017259856980708296875 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.hi) = N3.frac (75644017259856980708296875) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81492452967016999051541755965957 : Int) * 345079247461509963356045312 + (75644017259856980708296875 : Int) * 88340287350146550619147599872000) * (88340287350146550619147599872000 : Int) = (-62127584548493611990217755965957 : Int) * 88340287350146550619147599872000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.hi)) = N3.frac (-62127584548493611990217755965957) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-773259898354 : Int) * 441701436750732753095737999360000 ≤ (-310637922743209101952161657921963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346197756468540432056493342195712 rfl
  have hInt80 : (-310637922743209101952161657921963 : Int) * 1099511627776 < ((-773259898354 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95503680282192321039244657164287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.lo))) = N3.frac (-773259898354) 1099511627776 := root129_rdn_cert (-773259898354 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88340287350146550619147599872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-773259898351 : Int)-1) * 88340287350146550619147599872000 < (-62127584548493611990217755965957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55515835963419891080171899322367 rfl
  have hInt84 : (-62127584548493611990217755965957 : Int) * 1099511627776 ≤ (-773259898351 : Int) * 88340287350146550619147599872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32824451386726659538975700549632 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.hi))) = N3.frac (-773259898351) 1099511627776 := root129_rup_cert (-773259898351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P06.g.lo = N3.frac (-386629949177) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-773259898354 : Int) * 549755813888 = (-386629949177 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.lo))) = q11EdgeS002G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P06.g.hi = N3.frac (-773259898351) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-773259898351 : Int) * 1099511627776 = (-773259898351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P06AtanValue.hi))) = q11EdgeS002G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P06.l.lo = N3.frac (745295549485) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745295549485 : Int) * 2199023255552 = (745295549485 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.lo) = q11EdgeS002G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P06.l.hi = N3.frac (745295549487) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745295549487 : Int) * 2199023255552 = (745295549487 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P06LogValue.hi) = q11EdgeS002G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P06.a.lo = N3.frac (402392494957) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (402392494957 : Int) * 274877906944 = (402392494957 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G005082P06AtanValue.lo = q11EdgeS002G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P06.a.hi = N3.frac (1609569979831) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1609569979831 : Int) * 1099511627776 = (1609569979831 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082P06AtanValue.hi = q11EdgeS002G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P06_exact : edge (q11EdgeS002G005082X - pinnedEdge 6) q11EdgeS002G005082Y = q11EdgeS002G005082P06 := by
  rw [q11EdgeS002G005082P06U_exact]
  exact q11EdgeS002G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
