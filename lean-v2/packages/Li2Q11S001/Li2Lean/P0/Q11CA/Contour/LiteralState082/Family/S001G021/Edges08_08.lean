/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P08U : Rat := ((9226239419336426191 : Rat) / 8017826439554045000)
def q11EdgeS001G021082P08LogArgument : Rat := ((85871362876240293807089628639990768481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082P08AtanArgument : Rat := ((9226239419336426191 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082P08U_exact : q11EdgeS001G021082X - pinnedEdge 8 = q11EdgeS001G021082P08U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (40 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (9226239419336426191 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 8) = N3.frac (9226239419336426191) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P08U = N3.frac (9226239419336426191) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9226239419336426191 : Int) * 8017826439554045000 = (9226239419336426191 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 8) = q11EdgeS001G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P08LogArgument_exact : q11EdgeS001G021082P08U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P08LogArgument := by
  have hBridge1 : q11EdgeS001G021082P08U = N3.frac (9226239419336426191) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9226239419336426191 : Int) * (9226239419336426191 : Int) * (64285540814811894020098475862025000000 : Int) = (85123493822917354731089628639990768481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082P08U * q11EdgeS001G021082P08U) = N3.frac (85123493822917354731089628639990768481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08U ^ 2) = (q11EdgeS001G021082P08U * q11EdgeS001G021082P08U) := pow_two q11EdgeS001G021082P08U
  have hBridge8 : (q11EdgeS001G021082P08U ^ 2) = N3.frac (85123493822917354731089628639990768481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((85123493822917354731089628639990768481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P08U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P08LogArgument = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 = (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P08U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P08AtanArgument_exact : q11EdgeS001G021082P08U / q11EdgeS001G021082Y = q11EdgeS001G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P08U = N3.frac (9226239419336426191) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9226239419336426191 : Int) * 1603565287910809 * (864794226000000000 : Int) = (9226239419336426191 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P08U / q11EdgeS001G021082Y) = N3.frac (9226239419336426191) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P08AtanArgument = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9226239419336426191 : Int) * 864794226000000000 = (9226239419336426191 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P08U / q11EdgeS001G021082Y) = q11EdgeS001G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P08LogK : Int := 1
def q11EdgeS001G021082P08LogDown : Rat := ((734353019191 : Rat) / 1099511627776)
def q11EdgeS001G021082P08LogUp : Rat := ((91794127399 : Rat) / 137438953472)
def q11EdgeS001G021082P08LogY : Rat := ((-365158608585 : Rat) / 1833864646967)
theorem q11EdgeS001G021082P08LogK_exact : logRed q11EdgeS001G021082P08LogArgument = q11EdgeS001G021082P08LogK := by
  have hBridge1 : q11EdgeS001G021082P08LogArgument = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27973096512510393661894581312813909921 : Int) * 85871362876240293807089628639990768481 + (-37365912940167906424227258119908332764 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P08LogArgument.num = (85871362876240293807089628639990768481 : Int) ∧ q11EdgeS001G021082P08LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (27973096512510393661894581312813909921) (-37365912940167906424227258119908332764) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 85871362876240293807089628639990768481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85871362876240293807089628639990768481 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85871362876240293807089628639990768481 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85871362876240293807089628639990768481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P08LogArgument / pow2z (1 : Int)) = N3.frac (85871362876240293807089628639990768481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (128571081629623788040196951724050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128571081629623788040196951724049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (85871362876240293807089628639990768481 : Int) * 3 ≤ (4 : Int) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256670237889774270739518920976227694557 rfl
  have hBridge42 : (q11EdgeS001G021082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128571081629623788040196951724050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128571081629623788040196951724049999999 rfl
  have hInt45 : (2 : Int) * 128571081629623788040196951724050000000 ≤ (85871362876240293807089628639990768481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471925369473305340874982471872305443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85871362876240293807089628639990768481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G021082P08LogDown_exact : rdn (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK) = q11EdgeS001G021082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogArgument = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85871362876240293807089628639990768481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK) = N3.frac (85871362876240293807089628639990768481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128571081629623788040196951724050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734353019191 : Int) * 128571081629623788040196951724050000000 ≤ (85871362876240293807089628639990768481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31797505960741346252608755913914928256 rfl
  have hInt18 : (85871362876240293807089628639990768481 : Int) * 1099511627776 < ((734353019191 : Int)+1) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96773575668882441787588195810135071743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK)) = N3.frac (734353019191) 1099511627776 := root129_rdn_cert (734353019191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P08LogDown = N3.frac (734353019191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734353019191 : Int) * 1099511627776 = (734353019191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK)) = q11EdgeS001G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P08LogUp_exact : rup (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK) = q11EdgeS001G021082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogArgument = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85871362876240293807089628639990768481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (85871362876240293807089628639990768481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK) = N3.frac (85871362876240293807089628639990768481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128571081629623788040196951724050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734353019192 : Int)-1) * 128571081629623788040196951724050000000 < (85871362876240293807089628639990768481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31797505960741346252608755913914928255 rfl
  have hInt18 : (85871362876240293807089628639990768481 : Int) * 1099511627776 ≤ (734353019192 : Int) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96773575668882441787588195810135071744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK)) = N3.frac (734353019192) 1099511627776 := root129_rup_cert (734353019192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P08LogUp = N3.frac (91794127399) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734353019192 : Int) * 137438953472 = (91794127399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P08LogArgument / pow2z q11EdgeS001G021082P08LogK)) = q11EdgeS001G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P08LogY_exact : logCoordinate q11EdgeS001G021082P08LogDown = q11EdgeS001G021082P08LogY := by
  have hBridge1 : q11EdgeS001G021082P08LogDown = N3.frac (734353019191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734353019191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365158608585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P08LogDown - (1 : Rat)) = N3.frac (-365158608585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734353019191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833864646967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P08LogDown + (1 : Rat)) = N3.frac (1833864646967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365158608585 : Int) * 1099511627776 * (1833864646967 : Int) = (-365158608585 : Int) * 1099511627776 * (1833864646967 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P08LogDown - (1 : Rat)) / (q11EdgeS001G021082P08LogDown + (1 : Rat))) = N3.frac (-365158608585) (1833864646967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P08LogDown = ((q11EdgeS001G021082P08LogDown - (1 : Rat)) / (q11EdgeS001G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P08LogDown = N3.frac (-365158608585) (1833864646967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt23 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365158608585 : Int) * 1833864646967 = (-365158608585 : Int) * 1833864646967 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P08LogDown = q11EdgeS001G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P08LogH0 : Rat := ((33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348 : Rat) / 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573)
def q11EdgeS001G021082P08LogH1 : Rat := ((10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037 : Rat) / 29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671)
def q11EdgeS001G021082P08LogH2 : Rat := ((3014418298843848503412999350162917392426958385139104857802203870643219451488 : Rat) / 14644157777831214686810832955486727183080814347591367933942074609916754158065)
def q11EdgeS001G021082P08LogH3 : Rat := ((128372916959917662792998380653441747329593071463831 : Rat) / 870883050916561240805162888384949696491942627703917)
def q11EdgeS001G021082P08LogH4 : Rat := ((38193722262162994086610004 : Rat) / 332942894796144554687609811)
def q11EdgeS001G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P08LogP1 : Rat := ((133340809423733235702225 : Rat) / 3363059543395399542299089)
def q11EdgeS001G021082P08LogP2 : Rat := ((17779771457776346076994584238727367388869950625 : Rat) / 11310169492422873257209907641362983071323930229921)
def q11EdgeS001G021082P08LogP3 : Rat := ((2370769117548887416820071192632025178945618395887248362270722952640625 : Rat) / 38036773448912245939768397286978512163846271032704851776472921064718841969)
def q11EdgeS001G021082P08LogP4 : Rat := ((316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625 : Rat) / 127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241)
def q11EdgeS001G021082P08LogP5 : Rat := ((42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625 : Rat) / 430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449)
def q11EdgeS001G021082P08LogP6 : Rat := ((5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625 : Rat) / 1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961)
theorem q11EdgeS001G021082P08LogH6_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 6 0 = q11EdgeS001G021082P08LogH6 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P08LogH5_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 5 1 = q11EdgeS001G021082P08LogH5 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363059543395399542299089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH6)) = q11EdgeS001G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 5 0 q11EdgeS001G021082P08LogH6 q11EdgeS001G021082P08LogH5 q11EdgeS001G021082P08LogH6_exact hBridge32
theorem q11EdgeS001G021082P08LogH4_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 4 2 = q11EdgeS001G021082P08LogH4 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH4 = N3.frac (38193722262162994086610004) (332942894796144554687609811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36993654977349394965289979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (1 : Int) * (36993654977349394965289979 : Int) = (133340809423733235702225 : Int) * 3363059543395399542299089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH5) = N3.frac (133340809423733235702225) (36993654977349394965289979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36993654977349394965289979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332942894796144554687609811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36993654977349394965289979 + (133340809423733235702225 : Int) * 9) * (332942894796144554687609811 : Int) = (38193722262162994086610004 : Int) * 9 * 36993654977349394965289979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH5)) = N3.frac (38193722262162994086610004) (332942894796144554687609811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332942894796144554687609811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332942894796144554687609811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38193722262162994086610004 : Int) * 332942894796144554687609811 = (38193722262162994086610004 : Int) * 332942894796144554687609811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH5)) = q11EdgeS001G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 4 1 q11EdgeS001G021082P08LogH5 q11EdgeS001G021082P08LogH4 q11EdgeS001G021082P08LogH5_exact hBridge32
theorem q11EdgeS001G021082P08LogH3_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 3 3 = q11EdgeS001G021082P08LogH3 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH3 = N3.frac (128372916959917662792998380653441747329593071463831) (870883050916561240805162888384949696491942627703917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH4 = N3.frac (38193722262162994086610004) (332942894796144554687609811) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332942894796144554687609811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124411864416651605829308984054992813784563232529131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (38193722262162994086610004 : Int) * (124411864416651605829308984054992813784563232529131 : Int) = (565864649038008137669913799778419077861405562100 : Int) * 3363059543395399542299089 * 332942894796144554687609811 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH4) = N3.frac (565864649038008137669913799778419077861405562100) (124411864416651605829308984054992813784563232529131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124411864416651605829308984054992813784563232529131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (870883050916561240805162888384949696491942627703917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124411864416651605829308984054992813784563232529131 + (565864649038008137669913799778419077861405562100 : Int) * 7) * (870883050916561240805162888384949696491942627703917 : Int) = (128372916959917662792998380653441747329593071463831 : Int) * 7 * 124411864416651605829308984054992813784563232529131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH4)) = N3.frac (128372916959917662792998380653441747329593071463831) (870883050916561240805162888384949696491942627703917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (870883050916561240805162888384949696491942627703917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (870883050916561240805162888384949696491942627703917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128372916959917662792998380653441747329593071463831 : Int) * 870883050916561240805162888384949696491942627703917 = (128372916959917662792998380653441747329593071463831 : Int) * 870883050916561240805162888384949696491942627703917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH4)) = q11EdgeS001G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 3 2 q11EdgeS001G021082P08LogH4 q11EdgeS001G021082P08LogH3 q11EdgeS001G021082P08LogH4_exact hBridge32
theorem q11EdgeS001G021082P08LogH2_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 2 4 = q11EdgeS001G021082P08LogH2 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH2 = N3.frac (3014418298843848503412999350162917392426958385139104857802203870643219451488) (14644157777831214686810832955486727183080814347591367933942074609916754158065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH3 = N3.frac (128372916959917662792998380653441747329593071463831) (870883050916561240805162888384949696491942627703917) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (870883050916561240805162888384949696491942627703917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2928831555566242937362166591097345436616162869518273586788414921983350831613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (128372916959917662792998380653441747329593071463831 : Int) * (2928831555566242937362166591097345436616162869518273586788414921983350831613 : Int) = (17117348655521113210166551813114391162159103124166254202757789731973723975 : Int) * 3363059543395399542299089 * 870883050916561240805162888384949696491942627703917 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH3) = N3.frac (17117348655521113210166551813114391162159103124166254202757789731973723975) (2928831555566242937362166591097345436616162869518273586788414921983350831613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2928831555566242937362166591097345436616162869518273586788414921983350831613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14644157777831214686810832955486727183080814347591367933942074609916754158065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2928831555566242937362166591097345436616162869518273586788414921983350831613 + (17117348655521113210166551813114391162159103124166254202757789731973723975 : Int) * 5) * (14644157777831214686810832955486727183080814347591367933942074609916754158065 : Int) = (3014418298843848503412999350162917392426958385139104857802203870643219451488 : Int) * 5 * 2928831555566242937362166591097345436616162869518273586788414921983350831613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH3)) = N3.frac (3014418298843848503412999350162917392426958385139104857802203870643219451488) (14644157777831214686810832955486727183080814347591367933942074609916754158065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14644157777831214686810832955486727183080814347591367933942074609916754158065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14644157777831214686810832955486727183080814347591367933942074609916754158065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3014418298843848503412999350162917392426958385139104857802203870643219451488 : Int) * 14644157777831214686810832955486727183080814347591367933942074609916754158065 = (3014418298843848503412999350162917392426958385139104857802203870643219451488 : Int) * 14644157777831214686810832955486727183080814347591367933942074609916754158065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH3)) = q11EdgeS001G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 2 3 q11EdgeS001G021082P08LogH3 q11EdgeS001G021082P08LogH2 q11EdgeS001G021082P08LogH3_exact hBridge32
theorem q11EdgeS001G021082P08LogH1_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 1 5 = q11EdgeS001G021082P08LogH1 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH1 = N3.frac (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037) (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH2 = N3.frac (3014418298843848503412999350162917392426958385139104857802203870643219451488) (14644157777831214686810832955486727183080814347591367933942074609916754158065) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14644157777831214686810832955486727183080814347591367933942074609916754158065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (3014418298843848503412999350162917392426958385139104857802203870643219451488 : Int) * (9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557 : Int) = (80388995181910348729525834114783591582601067376555212583513100899909795406654339169674116600232160 : Int) * 3363059543395399542299089 * 14644157777831214686810832955486727183080814347591367933942074609916754158065 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH2) = N3.frac (80388995181910348729525834114783591582601067376555212583513100899909795406654339169674116600232160) (9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557 + (80388995181910348729525834114783591582601067376555212583513100899909795406654339169674116600232160 : Int) * 3) * (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 : Int) = (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037 : Int) * 3 * 9849834913944646735694206910562193804719792872994228576630640198547895941230228613905177738122300557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH2)) = N3.frac (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037) (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037 : Int) * 29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 = (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037 : Int) * 29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH2)) = q11EdgeS001G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 1 4 q11EdgeS001G021082P08LogH2 q11EdgeS001G021082P08LogH1 q11EdgeS001G021082P08LogH2_exact hBridge32
theorem q11EdgeS001G021082P08LogH0_exact : hsum (q11EdgeS001G021082P08LogY ^ 2) 0 6 = q11EdgeS001G021082P08LogH0 := by
  have hBridge1 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt2 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge6 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge8 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P08LogH0 = N3.frac (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348) (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P08LogH1 = N3.frac (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037) (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671) := rfl
  have hInt19 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133340809423733235702225 : Int) * (10091001899490377781882784412906544579467596075123894214381179501247625327450191631414200087922997037 : Int) * (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) = (448514120391492182500077484849498621197292740541687386559396428060657399454755016889938983576433667060305185041717096435775 : Int) * 3363059543395399542299089 * 29549504741833940207082620731686581414159378618982685729891920595643687823690685841715533214366901671 := rfl
  have hBridge23 : ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH1) = N3.frac (448514120391492182500077484849498621197292740541687386559396428060657399454755016889938983576433667060305185041717096435775) (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 + (448514120391492182500077484849498621197292740541687386559396428060657399454755016889938983576433667060305185041717096435775 : Int) * 1) * (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) = (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348 : Int) * 1 * 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH1)) = N3.frac (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348) (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348 : Int) * 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 = (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348 : Int) * 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P08LogY ^ 2) * q11EdgeS001G021082P08LogH1)) = q11EdgeS001G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 0 5 q11EdgeS001G021082P08LogH1 q11EdgeS001G021082P08LogH0 q11EdgeS001G021082P08LogH1_exact hBridge32
theorem q11EdgeS001G021082P08LogP0_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P08LogP0 := by
  have hBridge1 : q11EdgeS001G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P08LogP1_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P08LogP1 := by
  have hBridge1 : q11EdgeS001G021082P08LogP1 = N3.frac (133340809423733235702225) (3363059543395399542299089) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133340809423733235702225 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP0 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133340809423733235702225 : Int) * 3363059543395399542299089 = (133340809423733235702225 : Int) * 3363059543395399542299089 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP0 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 0 q11EdgeS001G021082P08LogP0 q11EdgeS001G021082P08LogP1 q11EdgeS001G021082P08LogP0_exact hBridge19
theorem q11EdgeS001G021082P08LogP2_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P08LogP2 := by
  have hBridge1 : q11EdgeS001G021082P08LogP2 = N3.frac (17779771457776346076994584238727367388869950625) (11310169492422873257209907641362983071323930229921) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP1 = N3.frac (133340809423733235702225) (3363059543395399542299089) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11310169492422873257209907641362983071323930229921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133340809423733235702225 : Int) * (133340809423733235702225 : Int) * (11310169492422873257209907641362983071323930229921 : Int) = (17779771457776346076994584238727367388869950625 : Int) * 3363059543395399542299089 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP1 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (17779771457776346076994584238727367388869950625) (11310169492422873257209907641362983071323930229921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11310169492422873257209907641362983071323930229921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11310169492422873257209907641362983071323930229921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17779771457776346076994584238727367388869950625 : Int) * 11310169492422873257209907641362983071323930229921 = (17779771457776346076994584238727367388869950625 : Int) * 11310169492422873257209907641362983071323930229921 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP1 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 1 q11EdgeS001G021082P08LogP1 q11EdgeS001G021082P08LogP2 q11EdgeS001G021082P08LogP1_exact hBridge19
theorem q11EdgeS001G021082P08LogP3_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P08LogP3 := by
  have hBridge1 : q11EdgeS001G021082P08LogP3 = N3.frac (2370769117548887416820071192632025178945618395887248362270722952640625) (38036773448912245939768397286978512163846271032704851776472921064718841969) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP2 = N3.frac (17779771457776346076994584238727367388869950625) (11310169492422873257209907641362983071323930229921) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (11310169492422873257209907641362983071323930229921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38036773448912245939768397286978512163846271032704851776472921064718841969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17779771457776346076994584238727367388869950625 : Int) * (133340809423733235702225 : Int) * (38036773448912245939768397286978512163846271032704851776472921064718841969 : Int) = (2370769117548887416820071192632025178945618395887248362270722952640625 : Int) * 11310169492422873257209907641362983071323930229921 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP2 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (2370769117548887416820071192632025178945618395887248362270722952640625) (38036773448912245939768397286978512163846271032704851776472921064718841969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38036773448912245939768397286978512163846271032704851776472921064718841969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38036773448912245939768397286978512163846271032704851776472921064718841969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2370769117548887416820071192632025178945618395887248362270722952640625 : Int) * 38036773448912245939768397286978512163846271032704851776472921064718841969 = (2370769117548887416820071192632025178945618395887248362270722952640625 : Int) * 38036773448912245939768397286978512163846271032704851776472921064718841969 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP2 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 2 q11EdgeS001G021082P08LogP2 q11EdgeS001G021082P08LogP3 q11EdgeS001G021082P08LogP2_exact hBridge19
theorem q11EdgeS001G021082P08LogP4_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P08LogP4 := by
  have hBridge1 : q11EdgeS001G021082P08LogP4 = N3.frac (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625) (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP3 = N3.frac (2370769117548887416820071192632025178945618395887248362270722952640625) (38036773448912245939768397286978512163846271032704851776472921064718841969) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (38036773448912245939768397286978512163846271032704851776472921064718841969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2370769117548887416820071192632025178945618395887248362270722952640625 : Int) * (133340809423733235702225 : Int) * (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 : Int) = (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625 : Int) * 38036773448912245939768397286978512163846271032704851776472921064718841969 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP3 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625) (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625 : Int) * 127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 = (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625 : Int) * 127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP3 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 3 q11EdgeS001G021082P08LogP3 q11EdgeS001G021082P08LogP4 q11EdgeS001G021082P08LogP3_exact hBridge19
theorem q11EdgeS001G021082P08LogP5_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P08LogP5 := by
  have hBridge1 : q11EdgeS001G021082P08LogP5 = N3.frac (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625) (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP4 = N3.frac (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625) (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316120273090758414490607179613878722329729210834992622659004597365317987472347249089937890625 : Int) * (133340809423733235702225 : Int) * (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 : Int) = (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625 : Int) * 127919933947333074489535154682625893567789517831093877618579742838284362873119852128638671923666241 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP4 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625) (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625 : Int) * 430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 = (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625 : Int) * 430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP4 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 4 q11EdgeS001G021082P08LogP4 q11EdgeS001G021082P08LogP5 q11EdgeS001G021082P08LogP4_exact hBridge19
theorem q11EdgeS001G021082P08LogP6_exact : (q11EdgeS001G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P08LogP6 := by
  have hBridge1 : q11EdgeS001G021082P08LogP6 = N3.frac (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625) (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961) := rfl
  have hBridge2 : q11EdgeS001G021082P08LogP5 = N3.frac (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625) (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449) := rfl
  have hBridge3 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hInt4 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge8 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge10 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge9.trans hBridge8
  have hInt11 : (430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42151733089173323599552954577656581411013966338468362783485974426447783360012818342784428748690250960789057119140625 : Int) * (133340809423733235702225 : Int) * (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 : Int) = (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625 : Int) * 430202354652087638895266250488374133532466868910145544438150669926752650079919430735520174661861918757396165399239034354449 * 3363059543395399542299089 := rfl
  have hBridge15 : (q11EdgeS001G021082P08LogP5 * (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625) (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625 : Int) * 1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 = (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625 : Int) * 1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 := rfl
  have hBridge19 : (q11EdgeS001G021082P08LogP5 * (q11EdgeS001G021082P08LogY ^ 2)) = q11EdgeS001G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08LogY ^ 2) 5 q11EdgeS001G021082P08LogP5 q11EdgeS001G021082P08LogP6 q11EdgeS001G021082P08LogP5_exact hBridge19
def q11EdgeS001G021082P08LogPositive : QI := ⟨((318325833703 : Rat) / 1099511627776), ((4973841207 : Rat) / 17179869184)⟩
theorem q11EdgeS001G021082P08LogPositive_exact : logPos q11EdgeS001G021082P08LogArgument q11EdgeS001G021082P08LogK = q11EdgeS001G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P08LogArgument q11EdgeS001G021082P08LogK q11EdgeS001G021082P08LogDown q11EdgeS001G021082P08LogUp q11EdgeS001G021082P08LogY q11EdgeS001G021082P08LogH0 q11EdgeS001G021082P08LogP6 q11EdgeS001G021082P08LogPositive
    q11EdgeS001G021082P08LogDown_exact q11EdgeS001G021082P08LogUp_exact q11EdgeS001G021082P08LogY_exact q11EdgeS001G021082P08LogH0_exact q11EdgeS001G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08LogDown = N3.frac (734353019191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P08LogUp = N3.frac (91794127399) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G021082P08LogY = N3.frac (-365158608585) (1833864646967) := rfl
  have hBridge7 : q11EdgeS001G021082P08LogH0 = N3.frac (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348) (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573) := rfl
  have hBridge8 : q11EdgeS001G021082P08LogP6 = N3.frac (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625) (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734353019191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734353019190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833864646967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833864646966 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365158608585 : Int) * 1 < (0 : Int) * 1833864646967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365158608584 rfl
  have hBridge16 : q11EdgeS001G021082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P08LogY) = N3.frac (365158608585) (1833864646967) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365158608585) (1833864646967))
  have hInt18 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365158608585 : Int) * (33574095428602240377435578772454306903197241646622894308296998012420611455608551183524992432539801411379809920783122741728348 : Int) * (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) = (-12259869971208403307638081175023577034262065047490830349823247815148021026904930044603741212238888361011670575634944173920793873730667580 : Int) * 1833864646967 * 33125581308210748194935501287604808281999948906081206921737601584359954056153796166635053448963367744319504735741405645292573 := rfl
  have hBridge22 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0) = N3.frac (-12259869971208403307638081175023577034262065047490830349823247815148021026904930044603741212238888361011670575634944173920793873730667580) (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12259869971208403307638081175023577034262065047490830349823247815148021026904930044603741212238888361011670575634944173920793873730667580 : Int) * (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) = (-24519739942416806615276162350047154068524130094981660699646495630296042053809860089207482424477776722023341151269888347841587747461335160 : Int) * 1 * 60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) = N3.frac (-24519739942416806615276162350047154068524130094981660699646495630296042053809860089207482424477776722023341151269888347841587747461335160) (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2653228282251783597325087619449304702375360899793486422920307463504564335932387737473916546753395643473781295976702629830879381897474914037506557504490876467287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365158608585 : Int) * (5620546208723530362315139654810137051213519270494844782585098489606921005960274641526610869793602015595957685239437128898958086660400390625 : Int) * (2653228282251783597325087619449304702375360899793486422920307463504564335932387737473916546753395643473781295976702629830879381897474914037506557504490876467287 : Int) = (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 1833864646967 * 1446796134403875592984488955044342941571425700135296556062990754548660553808305971312827562135079946837668076940874511754480777002171403808395796961 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) = N3.frac (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625) (2653228282251783597325087619449304702375360899793486422920307463504564335932387737473916546753395643473781295976702629830879381897474914037506557504490876467287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833864646967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365158608585 : Int) * (-365158608585 : Int) * (3363059543395399542299089 : Int) = (133340809423733235702225 : Int) * 1833864646967 * 1833864646967 := rfl
  have hBridge37 : (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) = N3.frac (133340809423733235702225) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P08LogY ^ 2) = (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogY) := pow_two q11EdgeS001G021082P08LogY
  have hBridge39 : (q11EdgeS001G021082P08LogY ^ 2) = N3.frac (133340809423733235702225) (3363059543395399542299089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3363059543395399542299089 - (133340809423733235702225 : Int) * 1) * (3363059543395399542299089 : Int) = (3229718733971666306596864 : Int) * 1 * 3363059543395399542299089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2)) = N3.frac (3229718733971666306596864) (3363059543395399542299089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2653228282251783597325087619449304702375360899793486422920307463504564335932387737473916546753395643473781295976702629830879381897474914037506557504490876467287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3363059543395399542299089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2548031332219727817644969417420819026793353008580167215357299060255130482977073391269102659455863010315582081493208278238613305726401760864192482922043499610112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3229718733971666306596864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 3363059543395399542299089 * (2548031332219727817644969417420819026793353008580167215357299060255130482977073391269102659455863010315582081493208278238613305726401760864192482922043499610112 : Int) = (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 2653228282251783597325087619449304702375360899793486422920307463504564335932387737473916546753395643473781295976702629830879381897474914037506557504490876467287 * (3229718733971666306596864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))) = N3.frac (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625) (2548031332219727817644969417420819026793353008580167215357299060255130482977073391269102659455863010315582081493208278238613305726401760864192482922043499610112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2548031332219727817644969417420819026793353008580167215357299060255130482977073391269102659455863010315582081493208278238613305726401760864192482922043499610112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * (1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 : Int) = (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 1 * 2548031332219727817644969417420819026793353008580167215357299060255130482977073391269102659455863010315582081493208278238613305726401760864192482922043499610112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2)))) = N3.frac (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625) (1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G021082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G021082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G021082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91794127399 : Int) * 1099511627776 - (734353019191 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734353019191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734353019191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734353019191 : Int) = (1 : Int) * 1099511627776 * (734353019191 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) / q11EdgeS001G021082P08LogDown) = N3.frac (1) (734353019191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24519739942416806615276162350047154068524130094981660699646495630296042053809860089207482424477776722023341151269888347841587747461335160 : Int) * 1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 - (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091) * (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) = (-3599630170918413411818064205430754556349185077400239431535236865195331154181893142627670928906871219549573620501484081770188835416332915778941870692121136379295 : Int) * 60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 * 1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) = N3.frac (-3599630170918413411818064205430754556349185077400239431535236865195331154181893142627670928906871219549573620501484081770188835416332915778941870692121136379295) (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3599630170918413411818064205430754556349185077400239431535236865195331154181893142627670928906871219549573620501484081770188835416332915778941870692121136379295 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) * (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Int) = (1231161307217767921831352386288170296698844096679708039203020365859672734932214081809355289614593121074057752389271280055785541578981847690664458215266064773887533126579231957 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogK : Rat) * L2.lo)) = N3.frac (1231161307217767921831352386288170296698844096679708039203020365859672734932214081809355289614593121074057752389271280055785541578981847690664458215266064773887533126579231957) (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24519739942416806615276162350047154068524130094981660699646495630296042053809860089207482424477776722023341151269888347841587747461335160 : Int) * 1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 + (2052390833065181336051997315630426847974283582554981765224321403820048358122462379884316885464568318150271377892570254557330827981145656059615478515625 : Int) * 60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091) * (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) = (-3599630142184941748905525500702792137523209205760269275765492152054831500701216128913197610526434823045617166397684791274205271613701324042902685857504437160545 : Int) * 60747832471358557756940325566128565673081554081362650370965603527711567013840821100983070197510382140551883671862697490708805210072076091 * 1274015666109863908822484708710409513396676504290083607678649530127565241488536695634551329727931505157791040746604139119306652863200880432096241461021749805056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) = N3.frac (-3599630142184941748905525500702792137523209205760269275765492152054831500701216128913197610526434823045617166397684791274205271613701324042902685857504437160545) (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734353019191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3599630142184941748905525500702792137523209205760269275765492152054831500701216128913197610526434823045617166397684791274205271613701324042902685857504437160545 : Int) * 734353019191 + (1 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) * (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) = (-3599630142172797576511989646750522834118752949765050727293856002226913325976914239281995459848162404138947582017681518395108407910431595124258602582395502414433 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 * 734353019191 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) / q11EdgeS001G021082P08LogDown)) = N3.frac (-3599630142172797576511989646750522834118752949765050727293856002226913325976914239281995459848162404138947582017681518395108407910431595124258602582395502414433) (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3599630142172797576511989646750522834118752949765050727293856002226913325976914239281995459848162404138947582017681518395108407910431595124258602582395502414433 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392) * (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Int) = (1231161320924745687541702741600041238620168598001577684719967920685669331010480917049036736524082071936974650063783229552619802896772618044228918340124940109526854306077500203 : Int) * 8918109662769047361757392960972866593776735530030585253750546710892956690419756869441859308095520536104537285226228973835146570042406163024673690227152248635392 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) / q11EdgeS001G021082P08LogDown)) + ((q11EdgeS001G021082P08LogK : Rat) * L2.hi)) = N3.frac (1231161320924745687541702741600041238620168598001577684719967920685669331010480917049036736524082071936974650063783229552619802896772618044228918340124940109526854306077500203) (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318325833703 : Int) * 4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 ≤ (1231161307217767921831352386288170296698844096679708039203020365859672734932214081809355289614593121074057752389271280055785541578981847690664458215266064773887533126579231957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3216718413171088813563445353154178246348285302914973291667963561942336606086757693736545182571056958530650351795119331571522603473568968122592507074596239558253979676948037632 rfl
  have hInt115 : (1231161307217767921831352386288170296698844096679708039203020365859672734932214081809355289614593121074057752389271280055785541578981847690664458215266064773887533126579231957 : Int) * 1099511627776 < ((318325833703 : Int)+1) * 4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035767654967533166034310537202298820538967280603334038344618602294188305040216826680601170242435118392976207093425215430862807809164073175641331115078256441746020323051962367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogK : Rat) * L2.lo))) = N3.frac (318325833703) 1099511627776 := root129_rdn_cert (318325833703 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318325837248 : Int)-1) * 4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 < (1231161320924745687541702741600041238620168598001577684719967920685669331010480917049036736524082071936974650063783229552619802896772618044228918340124940109526854306077500203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3387527995521669219331757417749312572245486964056902728631295303148397483347204134528991715127374338716788268420587575528305757104333202808096185437630791260067177809500438527 rfl
  have hInt119 : (1231161320924745687541702741600041238620168598001577684719967920685669331010480917049036736524082071936974650063783229552619802896772618044228918340124940109526854306077500203 : Int) * 1099511627776 ≤ (318325837248 : Int) * 4252486068138621979597755890356477066887252583518307330012582164236524911126974520417146352813492076923626558888544547002385411282733041298233838189674496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 864958072616952760265998472607164494641765619461404601381286861088127427779770385888154637686117738206838290467956971474079654178399838490137652752043704739932822190499561472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) / q11EdgeS001G021082P08LogDown)) + ((q11EdgeS001G021082P08LogK : Rat) * L2.hi))) = N3.frac (318325837248) 1099511627776 := root129_rup_cert (318325837248 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P08LogPositive.lo = N3.frac (318325833703) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G021082P08LogPositive.hi = N3.frac (4973841207) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318325833703 : Int) * 1099511627776 = (318325833703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogK : Rat) * L2.lo))) = q11EdgeS001G021082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318325837248 : Int) * 17179869184 = (4973841207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P08LogY * q11EdgeS001G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P08LogY) * q11EdgeS001G021082P08LogP6) / ((1 : Rat) - (q11EdgeS001G021082P08LogY ^ 2))))) + ((q11EdgeS001G021082P08LogUp - q11EdgeS001G021082P08LogDown) / q11EdgeS001G021082P08LogDown)) + ((q11EdgeS001G021082P08LogK : Rat) * L2.hi))) = q11EdgeS001G021082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P08LogValue : QI := ⟨((318325833703 : Rat) / 1099511627776), ((4973841207 : Rat) / 17179869184)⟩
theorem q11EdgeS001G021082P08LogValue_exact : logI q11EdgeS001G021082P08LogArgument = q11EdgeS001G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P08LogArgument q11EdgeS001G021082P08LogK q11EdgeS001G021082P08LogPositive q11EdgeS001G021082P08LogValue q11EdgeS001G021082P08LogK_exact q11EdgeS001G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08LogArgument = N3.frac (85871362876240293807089628639990768481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (85871362876240293807089628639990768481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85871362876240293807089628639990768480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P08LogPositive.lo = N3.frac (318325833703) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082P08LogPositive.hi = N3.frac (4973841207) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G021082P08LogValue.lo = N3.frac (318325833703) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082P08LogValue.hi = N3.frac (4973841207) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318325833703 : Int) * 1099511627776 = (318325833703 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082P08LogPositive.lo = q11EdgeS001G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4973841207 : Int) * 17179869184 = (4973841207 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G021082P08LogPositive.hi = q11EdgeS001G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P08AtanMagnitude : Rat := ((9226239419336426191 : Rat) / 864794226000000000)
def q11EdgeS001G021082P08AtanReduced : Rat := ((864794226000000000 : Rat) / 9226239419336426191)
def q11EdgeS001G021082P08AtanRatio : Rat := ((864794226000000000 : Rat) / 9226239419336426191)
def q11EdgeS001G021082P08AtanDown : Rat := ((25764866483 : Rat) / 274877906944)
def q11EdgeS001G021082P08AtanUp : Rat := ((103059465933 : Rat) / 1099511627776)
def q11EdgeS001G021082P08AtanIndex : Nat := 0
theorem q11EdgeS001G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P08AtanArgument = q11EdgeS001G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P08AtanArgument = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (9226239419336426191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9226239419336426191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P08AtanMagnitude = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9226239419336426191 : Int) * 864794226000000000 = (9226239419336426191 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P08AtanArgument = q11EdgeS001G021082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P08AtanMagnitude = q11EdgeS001G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P08AtanMagnitude = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (9226239419336426191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8361445193336426190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (9226239419336426191 : Int) = (864794226000000000 : Int) * 1 * (9226239419336426191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P08AtanMagnitude) = N3.frac (864794226000000000) (9226239419336426191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P08AtanReduced = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hInt14 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 9226239419336426191 = (864794226000000000 : Int) * 9226239419336426191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P08AtanMagnitude) = q11EdgeS001G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P08AtanIndex_exact : atIdx q11EdgeS001G021082P08AtanReduced = q11EdgeS001G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P08AtanReduced = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9226239419336426191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9226239419336426190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 9226239419336426191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2307885611336426190 rfl
  have hBridge13 : q11EdgeS001G021082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P08AtanIndex]
theorem q11EdgeS001G021082P08AtanRatio_exact : (q11EdgeS001G021082P08AtanReduced - (q11EdgeS001G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P08AtanReduced * ((q11EdgeS001G021082P08AtanIndex : Rat) / 4)) = q11EdgeS001G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P08AtanReduced = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 9226239419336426191) * (9226239419336426191 : Int) = (864794226000000000 : Int) * 9226239419336426191 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P08AtanReduced - ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (9226239419336426191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9226239419336426191 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P08AtanReduced * ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P08AtanReduced * ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (9226239419336426191 : Int) = (864794226000000000 : Int) * 9226239419336426191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P08AtanReduced - ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P08AtanReduced * ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (9226239419336426191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P08AtanRatio = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hInt35 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9226239419336426191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 9226239419336426191 = (864794226000000000 : Int) * 9226239419336426191 := rfl
  have hBridge38 : ((q11EdgeS001G021082P08AtanReduced - ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P08AtanReduced * ((q11EdgeS001G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P08AtanDown_exact : rdn q11EdgeS001G021082P08AtanRatio = q11EdgeS001G021082P08AtanDown := by
  have hBridge1 : q11EdgeS001G021082P08AtanRatio = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hInt2 : 0 < (9226239419336426191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103059465932 : Int) * 9226239419336426191 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2968144298002974988 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((103059465932 : Int)+1) * 9226239419336426191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258095121333451202 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P08AtanRatio) = N3.frac (103059465932) 1099511627776 := root129_rdn_cert (103059465932 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103059465932 : Int) * 274877906944 = (25764866483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P08AtanRatio) = q11EdgeS001G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P08AtanUp_exact : rup q11EdgeS001G021082P08AtanRatio = q11EdgeS001G021082P08AtanUp := by
  have hBridge1 : q11EdgeS001G021082P08AtanRatio = N3.frac (864794226000000000) (9226239419336426191) := rfl
  have hInt2 : 0 < (9226239419336426191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103059465933 : Int)-1) * 9226239419336426191 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2968144298002974987 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (103059465933 : Int) * 9226239419336426191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6258095121333451203 rfl
  have hBridge5 : (rup q11EdgeS001G021082P08AtanRatio) = N3.frac (103059465933) 1099511627776 := root129_rup_cert (103059465933 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P08AtanUp = N3.frac (103059465933) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103059465933 : Int) * 1099511627776 = (103059465933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P08AtanRatio) = q11EdgeS001G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P08AtanH0 : Rat := ((8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G021082P08AtanH1 : Rat := ((37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G021082P08AtanH2 : Rat := ((297068669437512545868432392254332891126530650293989967058177951348697053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G021082P08AtanH3 : Rat := ((561355724625295532132158535414928278129983129519 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G021082P08AtanH4 : Rat := ((825162045881076206506895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P08AtanP1 : Rat := ((663828344886816789289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G021082P08AtanP2 : Rat := ((440668071475170578116671632596850625125521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G021082P08AtanP3 : Rat := ((292527956531827966276499106627568471755084302274171085833344569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G021082P08AtanP4 : Rat := ((194188349217646045335044080861481709506525518773906769585736148553269199617005521441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G021082P08AtanP5 : Rat := ((128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G021082P08AtanP6 : Rat := ((85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G021082P08AtanH6_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 6 0 = q11EdgeS001G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P08AtanH5_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 5 1 = q11EdgeS001G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-663828344886816789289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH6)) = q11EdgeS001G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 5 0 q11EdgeS001G021082P08AtanH6 q11EdgeS001G021082P08AtanH5 q11EdgeS001G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c46fd3d512a5e10e : q11EdgeS001G021082P08AtanH4 = N3.frac (825162045881076206506895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanH4_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 4 2 = q11EdgeS001G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH4 = N3.frac (825162045881076206506895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c46fd3d512a5e10e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-663828344886816789289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-663828344886816789289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH5) = N3.frac (-663828344886816789289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-663828344886816789289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825162045881076206506895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH5)) = N3.frac (825162045881076206506895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825162045881076206506895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825162045881076206506895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH5)) = q11EdgeS001G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 4 1 q11EdgeS001G021082P08AtanH5 q11EdgeS001G021082P08AtanH4 q11EdgeS001G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3560bc3a8b8082e6 : q11EdgeS001G021082P08AtanH3 = N3.frac (561355724625295532132158535414928278129983129519) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanH3_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 3 3 = q11EdgeS001G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH3 = N3.frac (561355724625295532132158535414928278129983129519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3560bc3a8b8082e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH4 = N3.frac (825162045881076206506895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c46fd3d512a5e10e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-663828344886816789289 : Int) * (825162045881076206506895 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-547765955180654395274672641010256553940647655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH4) = N3.frac (-547765955180654395274672641010256553940647655) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-547765955180654395274672641010256553940647655 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561355724625295532132158535414928278129983129519 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH4)) = N3.frac (561355724625295532132158535414928278129983129519) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561355724625295532132158535414928278129983129519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561355724625295532132158535414928278129983129519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH4)) = q11EdgeS001G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 3 2 q11EdgeS001G021082P08AtanH4 q11EdgeS001G021082P08AtanH3 q11EdgeS001G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82f5e0c67c0ec5b5 : q11EdgeS001G021082P08AtanH2 = N3.frac (297068669437512545868432392254332891126530650293989967058177951348697053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanH2_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 2 4 = q11EdgeS001G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH2 = N3.frac (297068669437512545868432392254332891126530650293989967058177951348697053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82f5e0c67c0ec5b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH3 = N3.frac (561355724625295532132158535414928278129983129519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3560bc3a8b8082e6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-663828344886816789289 : Int) * (561355724625295532132158535414928278129983129519 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-372643841570749634967094206108154756551601412627980122459775818921991 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH3) = N3.frac (-372643841570749634967094206108154756551601412627980122459775818921991) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-372643841570749634967094206108154756551601412627980122459775818921991 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297068669437512545868432392254332891126530650293989967058177951348697053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH3)) = N3.frac (297068669437512545868432392254332891126530650293989967058177951348697053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297068669437512545868432392254332891126530650293989967058177951348697053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297068669437512545868432392254332891126530650293989967058177951348697053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH3)) = q11EdgeS001G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 2 3 q11EdgeS001G021082P08AtanH3 q11EdgeS001G021082P08AtanH2 q11EdgeS001G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afe79000617481a6 : q11EdgeS001G021082P08AtanH1 = N3.frac (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanH1_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 1 5 = q11EdgeS001G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH1 = N3.frac (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afe79000617481a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH2 = N3.frac (297068669437512545868432392254332891126530650293989967058177951348697053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82f5e0c67c0ec5b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663828344886816789289 : Int) * (297068669437512545868432392254332891126530650293989967058177951348697053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-197202603150432848431995674367851786259810063257321182524210267620830378736133399814996265317 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH2) = N3.frac (-197202603150432848431995674367851786259810063257321182524210267620830378736133399814996265317) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-197202603150432848431995674367851786259810063257321182524210267620830378736133399814996265317 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH2)) = N3.frac (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH2)) = q11EdgeS001G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 1 4 q11EdgeS001G021082P08AtanH2 q11EdgeS001G021082P08AtanH1 q11EdgeS001G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37033ba2ab6733d6 : q11EdgeS001G021082P08AtanH0 = N3.frac (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanH0_exact : hsum (-q11EdgeS001G021082P08AtanDown ^ 2) 0 6 = q11EdgeS001G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge8 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (-663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P08AtanH0 = N3.frac (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37033ba2ab6733d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P08AtanH1 = N3.frac (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afe79000617481a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663828344886816789289 : Int) * (37447222239510870025808880647437456629971325851689180729231665236448136040890328930454187243163 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24858527559863297613466612414784874779149178881638575766131971377749811622768756361669739804571311315559833976881107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH1) = N3.frac (-24858527559863297613466612414784874779149178881638575766131971377749811622768756361669739804571311315559833976881107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24858527559863297613466612414784874779149178881638575766131971377749811622768756361669739804571311315559833976881107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH1)) = N3.frac (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P08AtanDown ^ 2)) * q11EdgeS001G021082P08AtanH1)) = q11EdgeS001G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P08AtanDown ^ 2) 0 5 q11EdgeS001G021082P08AtanH1 q11EdgeS001G021082P08AtanH0 q11EdgeS001G021082P08AtanH1_exact hBridge33
theorem q11EdgeS001G021082P08AtanP0_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9cdb7d9f5ff43af9 : q11EdgeS001G021082P08AtanP1 = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP1_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP1 = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cdb7d9f5ff43af9
  have hBridge2 : q11EdgeS001G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP0 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663828344886816789289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (663828344886816789289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP0 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 0 q11EdgeS001G021082P08AtanP0 q11EdgeS001G021082P08AtanP1 q11EdgeS001G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00837c2783dc51fb : q11EdgeS001G021082P08AtanP2 = N3.frac (440668071475170578116671632596850625125521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP2_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP2 = N3.frac (440668071475170578116671632596850625125521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_00837c2783dc51fb
  have hBridge2 : q11EdgeS001G021082P08AtanP1 = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cdb7d9f5ff43af9
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663828344886816789289 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (440668071475170578116671632596850625125521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP1 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (440668071475170578116671632596850625125521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440668071475170578116671632596850625125521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (440668071475170578116671632596850625125521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP1 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 1 q11EdgeS001G021082P08AtanP1 q11EdgeS001G021082P08AtanP2 q11EdgeS001G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_505f09ee3078fe0e : q11EdgeS001G021082P08AtanP3 = N3.frac (292527956531827966276499106627568471755084302274171085833344569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP3_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP3 = N3.frac (292527956531827966276499106627568471755084302274171085833344569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_505f09ee3078fe0e
  have hBridge2 : q11EdgeS001G021082P08AtanP2 = N3.frac (440668071475170578116671632596850625125521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_00837c2783dc51fb
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440668071475170578116671632596850625125521 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (292527956531827966276499106627568471755084302274171085833344569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP2 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (292527956531827966276499106627568471755084302274171085833344569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292527956531827966276499106627568471755084302274171085833344569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (292527956531827966276499106627568471755084302274171085833344569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP2 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 2 q11EdgeS001G021082P08AtanP2 q11EdgeS001G021082P08AtanP3 q11EdgeS001G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7da414883959859 : q11EdgeS001G021082P08AtanP4 = N3.frac (194188349217646045335044080861481709506525518773906769585736148553269199617005521441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP4_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP4 = N3.frac (194188349217646045335044080861481709506525518773906769585736148553269199617005521441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b7da414883959859
  have hBridge2 : q11EdgeS001G021082P08AtanP3 = N3.frac (292527956531827966276499106627568471755084302274171085833344569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_505f09ee3078fe0e
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292527956531827966276499106627568471755084302274171085833344569 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (194188349217646045335044080861481709506525518773906769585736148553269199617005521441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP3 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (194188349217646045335044080861481709506525518773906769585736148553269199617005521441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194188349217646045335044080861481709506525518773906769585736148553269199617005521441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (194188349217646045335044080861481709506525518773906769585736148553269199617005521441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP3 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 3 q11EdgeS001G021082P08AtanP3 q11EdgeS001G021082P08AtanP4 q11EdgeS001G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e58528390cba05c9 : q11EdgeS001G021082P08AtanP5 = N3.frac (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP5_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP5 = N3.frac (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e58528390cba05c9
  have hBridge2 : q11EdgeS001G021082P08AtanP4 = N3.frac (194188349217646045335044080861481709506525518773906769585736148553269199617005521441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b7da414883959859
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194188349217646045335044080861481709506525518773906769585736148553269199617005521441 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP4 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP4 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 4 q11EdgeS001G021082P08AtanP4 q11EdgeS001G021082P08AtanP5 q11EdgeS001G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d22771ddebb0348 : q11EdgeS001G021082P08AtanP6 = N3.frac (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanP6_exact : (q11EdgeS001G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P08AtanP6 = N3.frac (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d22771ddebb0348
  have hBridge2 : q11EdgeS001G021082P08AtanP5 = N3.frac (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e58528390cba05c9
  have hBridge3 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25764866483 : Int) * (25764866483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (663828344886816789289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P08AtanDown ^ 2) = (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanDown) := pow_two q11EdgeS001G021082P08AtanDown
  have hBridge10 : (q11EdgeS001G021082P08AtanDown ^ 2) = N3.frac (663828344886816789289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128907730457453158223435198351751424672869195097199390417509886830099136439477143525883188712892868645449 : Int) * (663828344886816789289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P08AtanP5 * (q11EdgeS001G021082P08AtanDown ^ 2)) = N3.frac (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P08AtanP5 * (q11EdgeS001G021082P08AtanDown ^ 2)) = q11EdgeS001G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P08AtanDown ^ 2) 5 q11EdgeS001G021082P08AtanP5 q11EdgeS001G021082P08AtanP6 q11EdgeS001G021082P08AtanP5_exact hBridge19
def q11EdgeS001G021082P08AtanSeries : QI := ⟨((215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Rat) / (45045 * 2 ^ 494)), ((215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G021082P08AtanShifted : QI := ⟨((215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Rat) / (45045 * 2 ^ 494)), ((215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G021082P08AtanPositive : QI := ⟨((64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Rat) / (859165191650390625 * 2 ^ 494)), ((64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G021082P08AtanValue : QI := ⟨((1624349595507 : Rat) / 1099511627776), ((1624349595509 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2716dcac1fa39676 : q11EdgeS001G021082P08AtanSeries.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bed523bfcc7b436f : q11EdgeS001G021082P08AtanSeries.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanSeries_exact : atser q11EdgeS001G021082P08AtanRatio = q11EdgeS001G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P08AtanRatio q11EdgeS001G021082P08AtanDown q11EdgeS001G021082P08AtanUp q11EdgeS001G021082P08AtanH0 q11EdgeS001G021082P08AtanP6 q11EdgeS001G021082P08AtanSeries
    q11EdgeS001G021082P08AtanDown_exact q11EdgeS001G021082P08AtanUp_exact q11EdgeS001G021082P08AtanH0_exact q11EdgeS001G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08AtanDown = N3.frac (25764866483) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G021082P08AtanUp = N3.frac (103059465933) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P08AtanH0 = N3.frac (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37033ba2ab6733d6
  have hBridge7 : q11EdgeS001G021082P08AtanP6 = N3.frac (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d22771ddebb0348
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25764866483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25764866483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25764866483 : Int) * (8508138439346816106795713009272566489883431856878534718261420318979214309517095916672732296018943232146625540173938733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (219211050908650710722745414640693816566586592026304212164685516408442727536951012498977441213730104815014280521579284051967186039 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) = N3.frac (219211050908650710722745414640693816566586592026304212164685516408442727536951012498977441213730104815014280521579284051967186039) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25764866483 : Int) * (85572605352687032119843414708974387618682562788212187122237160463956230143530430435466021992243926724746871017637900681795761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) = N3.frac (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat)) = N3.frac (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((219211050908650710722745414640693816566586592026304212164685516408442727536951012498977441213730104815014280521579284051967186039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) - ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat))) = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((219211050908650710722745414640693816566586592026304212164685516408442727536951012498977441213730104815014280521579284051967186039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2204766751514432507853298034843523398862044546598551207477852439614878603604081466417301604513306433630738623741462849106882450840378563 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215320543253021508602700235979980735276447482864864616089523662523757904694456196520946751032143795745921750012687727248509142574080175026265878012070747 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) + ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat))) = N3.frac (215320543253021508602700235979980735276447482864864616089523662523757904694456196520946751032143795745921750012687727248509142574080175026265878012070747) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103059465933 : Int) * 274877906944 - (25764866483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G021082P08AtanUp - q11EdgeS001G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((215320543253021508602700235979980735276447482864864616089523662523757904694456196520946751032143795745921750012687727248509142574080175026265878012070747 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) + ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P08AtanUp - q11EdgeS001G021082P08AtanDown)) = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P08AtanSeries.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2716dcac1fa39676
  have hBridge52 : q11EdgeS001G021082P08AtanSeries.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bed523bfcc7b436f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) - ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat))) = q11EdgeS001G021082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanH0) + ((q11EdgeS001G021082P08AtanDown * q11EdgeS001G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P08AtanUp - q11EdgeS001G021082P08AtanDown)) = q11EdgeS001G021082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9257db660ff2b317 : q11EdgeS001G021082P08AtanShifted.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e11eaf954e9a5de6 : q11EdgeS001G021082P08AtanShifted.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanShifted_exact : atanS q11EdgeS001G021082P08AtanReduced = q11EdgeS001G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P08AtanReduced q11EdgeS001G021082P08AtanRatio q11EdgeS001G021082P08AtanIndex q11EdgeS001G021082P08AtanSeries q11EdgeS001G021082P08AtanShifted
    q11EdgeS001G021082P08AtanIndex_exact q11EdgeS001G021082P08AtanRatio_exact q11EdgeS001G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08AtanSeries.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2716dcac1fa39676
  have hBridge5 : q11EdgeS001G021082P08AtanSeries.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bed523bfcc7b436f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P08AtanSeries.lo) = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P08AtanSeries.hi) = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P08AtanShifted.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9257db660ff2b317
  have hBridge17 : q11EdgeS001G021082P08AtanShifted.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e11eaf954e9a5de6
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P08AtanSeries.lo) = q11EdgeS001G021082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P08AtanSeries.hi) = q11EdgeS001G021082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_906f6b1b71af2109 : q11EdgeS001G021082P08AtanPositive.lo = N3.frac (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_852fe8e50591061a : q11EdgeS001G021082P08AtanPositive.hi = N3.frac (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P08AtanPositive_exact : atanP q11EdgeS001G021082P08AtanMagnitude = q11EdgeS001G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P08AtanMagnitude q11EdgeS001G021082P08AtanReduced q11EdgeS001G021082P08AtanShifted q11EdgeS001G021082P08AtanPositive
    q11EdgeS001G021082P08AtanReduced_exact q11EdgeS001G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08AtanMagnitude = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (9226239419336426191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8361445193336426190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P08AtanShifted.lo = N3.frac (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9257db660ff2b317
  have hBridge24 : q11EdgeS001G021082P08AtanShifted.hi = N3.frac (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e11eaf954e9a5de6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (215320543255116897424197555172607569895731653376862041695421918013382207159870077911863103637342405402203444720571538306797415213121203258608978631560027 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P08AtanShifted.hi) = N3.frac (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (215320543253006229569112240962701311921066017247710502120815734563890083177049665412223774747581523845802472799102666229846614236535864330881554188629157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P08AtanShifted.lo) = N3.frac (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P08AtanPositive.lo = N3.frac (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_906f6b1b71af2109
  have hBridge46 : q11EdgeS001G021082P08AtanPositive.hi = N3.frac (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_852fe8e50591061a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P08AtanShifted.hi) = q11EdgeS001G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P08AtanShifted.lo) = q11EdgeS001G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P08AtanValue_exact : atanI q11EdgeS001G021082P08AtanArgument = q11EdgeS001G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P08AtanArgument q11EdgeS001G021082P08AtanMagnitude q11EdgeS001G021082P08AtanPositive q11EdgeS001G021082P08AtanValue
    q11EdgeS001G021082P08AtanMagnitude_exact q11EdgeS001G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08AtanArgument = N3.frac (9226239419336426191) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (9226239419336426191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9226239419336426191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P08AtanPositive.lo = N3.frac (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_906f6b1b71af2109
  have hBridge10 : q11EdgeS001G021082P08AtanPositive.hi = N3.frac (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_852fe8e50591061a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1624349595507 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5785858989089877987619786162581803816101557176707326927765577476607196152920856032651884480352335585319251697127110603266704836141185864745049599131384978296052645888 rfl
  have hInt13 : (64919357006632533033067298754336565761556477046966581019869691286644253219251433473744040979209232201911731898147449640174882883118857129073161806871386681030645727313 : Int) * 1099511627776 < ((1624349595507 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38157629588717581406937728592428563759662693865900056038000274162869325714309250954322861898552350614960249587986564811834999559006795638886775706468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P08AtanPositive.lo) = N3.frac (1624349595507) 1099511627776 := root129_rdn_cert (1624349595507 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1624349595509 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6106283789143070534101273188556100053234336878668225652126537665151741523105671937740430307157931159933896511347690905448073134890378075032476413226226466087675887615 rfl
  have hInt17 : (64919357006672790827764198856563719856446928884069260794581058460312263812341455292130467184617787246513067039066571613903766064909593866433998706435987481798316572591 : Int) * 1099511627776 ≤ (1624349595509 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37837204788664388860456241566454267522529914163939157313639313974324780344124435049234316071746755040345604773765984509653631260257603428599348892373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G021082P08AtanPositive.hi) = N3.frac (1624349595509) 1099511627776 := root129_rup_cert (1624349595509 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P08AtanValue.lo = N3.frac (1624349595507) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082P08AtanValue.hi = N3.frac (1624349595509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624349595507 : Int) * 1099511627776 = (1624349595507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P08AtanPositive.lo) = q11EdgeS001G021082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624349595509 : Int) * 1099511627776 = (1624349595509 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P08AtanPositive.hi) = q11EdgeS001G021082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P08 : EV := ⟨⟨((-906873483515 : Rat) / 1099511627776), ((-453436740737 : Rat) / 549755813888)⟩, ⟨((318325833703 : Rat) / 2199023255552), ((4973841207 : Rat) / 34359738368)⟩, ⟨((1624349595507 : Rat) / 1099511627776), ((1624349595509 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082P08AtU_exact : edge q11EdgeS001G021082P08U q11EdgeS001G021082Y = q11EdgeS001G021082P08 := by
  refine q11Edge082_exact q11EdgeS001G021082P08U q11EdgeS001G021082Y q11EdgeS001G021082P08LogArgument q11EdgeS001G021082P08AtanArgument q11EdgeS001G021082P08LogValue q11EdgeS001G021082P08AtanValue q11EdgeS001G021082P08
    q11EdgeS001G021082P08LogArgument_exact q11EdgeS001G021082P08AtanArgument_exact q11EdgeS001G021082P08LogValue_exact q11EdgeS001G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P08U = N3.frac (9226239419336426191) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (9226239419336426191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9226239419336426191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P08LogValue.lo = N3.frac (318325833703) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082P08LogValue.hi = N3.frac (4973841207) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318325833703 : Int) * (2199023255552 : Int) = (318325833703 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) = N3.frac (318325833703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4973841207 : Int) * (34359738368 : Int) = (4973841207 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) = N3.frac (4973841207) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P08AtanValue.lo = N3.frac (1624349595507) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082P08AtanValue.hi = N3.frac (1624349595509) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318325833703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880697421849 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880697421849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9226239419336426191 : Int) * (-1880697421849 : Int) * (17631386799559036978950307840000 : Int) = (-17351764689307631535787179247159 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (-17351764689307631535787179247159) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1624349595507 : Int) * (13774520937155497639804928 : Int) = (2194887736249826785284375 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.lo) = N3.frac (2194887736249826785284375) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17351764689307631535787179247159 : Int) * 13774520937155497639804928 + (2194887736249826785284375 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (-14542308386907853250623179247159 : Int) * 17631386799559036978950307840000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.lo)) = N3.frac (-14542308386907853250623179247159) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4973841207 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-29385897161 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-29385897161) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9226239419336426191 : Int) * (-29385897161 : Int) * (275490418743109952796098560000 : Int) = (-271121322759384574909992943751 : Int) * 8017826439554045000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (-271121322759384574909992943751) (275490418743109952796098560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1624349595509 : Int) * (13774520937155497639804928 : Int) = (2194887736252529267240625 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.hi) = N3.frac (2194887736252529267240625) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-271121322759384574909992943751 : Int) * 13774520937155497639804928 + (2194887736252529267240625 : Int) * 275490418743109952796098560000) * (275490418743109952796098560000 : Int) = (-227223568034333989565180443751 : Int) * 275490418743109952796098560000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.hi)) = N3.frac (-227223568034333989565180443751) (275490418743109952796098560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-906873483515 : Int) * 17631386799559036978950307840000 ≤ (-14542308386907853250623179247159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6860396088942698502400944111616 rfl
  have hInt80 : (-14542308386907853250623179247159 : Int) * 1099511627776 < ((-906873483515 : Int)+1) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10770990710616338476549363728383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.lo))) = N3.frac (-906873483515) 1099511627776 := root129_rdn_cert (-906873483515 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275490418743109952796098560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-906873481474 : Int)-1) * 275490418743109952796098560000 < (-227223568034333989565180443751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68471038065063744610158772223 rfl
  have hInt84 : (-227223568034333989565180443751 : Int) * 1099511627776 ≤ (-906873481474 : Int) * 275490418743109952796098560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207019380678046208185939787776 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.hi))) = N3.frac (-906873481474) 1099511627776 := root129_rup_cert (-906873481474 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P08.g.lo = N3.frac (-906873483515) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-906873483515 : Int) * 1099511627776 = (-906873483515 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.lo))) = q11EdgeS001G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P08.g.hi = N3.frac (-453436740737) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-906873481474 : Int) * 549755813888 = (-453436740737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P08AtanValue.hi))) = q11EdgeS001G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P08.l.lo = N3.frac (318325833703) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318325833703 : Int) * 2199023255552 = (318325833703 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.lo) = q11EdgeS001G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P08.l.hi = N3.frac (4973841207) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4973841207 : Int) * 34359738368 = (4973841207 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P08LogValue.hi) = q11EdgeS001G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P08.a.lo = N3.frac (1624349595507) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624349595507 : Int) * 1099511627776 = (1624349595507 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082P08AtanValue.lo = q11EdgeS001G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P08.a.hi = N3.frac (1624349595509) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624349595509 : Int) * 1099511627776 = (1624349595509 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082P08AtanValue.hi = q11EdgeS001G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P08_exact : edge (q11EdgeS001G021082X - pinnedEdge 8) q11EdgeS001G021082Y = q11EdgeS001G021082P08 := by
  rw [q11EdgeS001G021082P08U_exact]
  exact q11EdgeS001G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
