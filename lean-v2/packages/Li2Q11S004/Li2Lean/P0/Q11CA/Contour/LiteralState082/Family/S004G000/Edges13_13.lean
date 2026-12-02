/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082F04U : Rat := ((1437295880114698175581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082F04LogArgument : Rat := ((2079325947381345766678231484041609904687561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082F04AtanArgument : Rat := ((1437295880114698175581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082F04U_exact : q11EdgeS004G000082X + frequencyEdge 4 = q11EdgeS004G000082F04U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 2 + (9 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (1437295880114698175581 : Int) * 212877805902500845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G000082X + frequencyEdge 4) = N3.frac (1437295880114698175581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082F04U = N3.frac (1437295880114698175581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1437295880114698175581 : Int) * 212877805902500845000 = (1437295880114698175581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X + frequencyEdge 4) = q11EdgeS004G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082F04LogArgument_exact : q11EdgeS004G000082F04U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082F04LogArgument := by
  have hBridge1 : q11EdgeS004G000082F04U = N3.frac (1437295880114698175581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1437295880114698175581 : Int) * (1437295880114698175581 : Int) * (45316960245862823602998225225714025000000 : Int) = (2065819446994684830425331484041609904687561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082F04U * q11EdgeS004G000082F04U) = N3.frac (2065819446994684830425331484041609904687561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04U ^ 2) = (q11EdgeS004G000082F04U * q11EdgeS004G000082F04U) := pow_two q11EdgeS004G000082F04U
  have hBridge8 : (q11EdgeS004G000082F04U ^ 2) = N3.frac (2065819446994684830425331484041609904687561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2065819446994684830425331484041609904687561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082F04U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082F04LogArgument = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 = (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082F04U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082F04AtanArgument_exact : q11EdgeS004G000082F04U / q11EdgeS004G000082Y = q11EdgeS004G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G000082F04U = N3.frac (1437295880114698175581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1437295880114698175581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (1437295880114698175581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082F04U / q11EdgeS004G000082Y) = N3.frac (1437295880114698175581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082F04AtanArgument = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437295880114698175581 : Int) * 116217470230000000000 = (1437295880114698175581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082F04U / q11EdgeS004G000082Y) = q11EdgeS004G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082F04LogK : Int := 6
def q11EdgeS004G000082F04LogDown : Rat := ((197070520469 : Rat) / 274877906944)
def q11EdgeS004G000082F04LogUp : Rat := ((788282081877 : Rat) / 1099511627776)
def q11EdgeS004G000082F04LogY : Rat := ((-77807386475 : Rat) / 471948427413)
theorem q11EdgeS004G000082F04LogK_exact : logRed q11EdgeS004G000082F04LogArgument = q11EdgeS004G000082F04LogK := by
  have hBridge1 : q11EdgeS004G000082F04LogArgument = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13440035780039660150154095093261854789959 : Int) * 2079325947381345766678231484041609904687561 + (616683356066925927873622994685363889327087 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082F04LogArgument.num = (2079325947381345766678231484041609904687561 : Int) ∧ q11EdgeS004G000082F04LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (-13440035780039660150154095093261854789959) (616683356066925927873622994685363889327087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2079325947381345766678231484041609904687561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2079325947381345766678231484041609904687561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2079325947381345766678231484041609904687561 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2079325947381345766678231484041609904687561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082F04LogArgument / pow2z (5 : Int)) = N3.frac (2079325947381345766678231484041609904687561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1450142727867610355295943207222848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450142727867610355295943207222848799999999 rfl
  have hInt41 : (4 : Int) * 1450142727867610355295943207222848800000000 < (2079325947381345766678231484041609904687561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437406930673595878850921623233434514062682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2079325947381345766678231484041609904687561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G000082F04LogDown_exact : rdn (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK) = q11EdgeS004G000082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogArgument = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2900285455735220710591886414445697600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2079325947381345766678231484041609904687561 : Int) * 1 * (2900285455735220710591886414445697600000000 : Int) = (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK) = N3.frac (2079325947381345766678231484041609904687561) (2900285455735220710591886414445697600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2900285455735220710591886414445697600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788282081876 : Int) * 2900285455735220710591886414445697600000000 ≤ (2079325947381345766678231484041609904687561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493582574144692470147208939487710209294336 rfl
  have hInt18 : (2079325947381345766678231484041609904687561 : Int) * 1099511627776 < ((788282081876 : Int)+1) * 2900285455735220710591886414445697600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2406702881590528240444677474957987390705663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK)) = N3.frac (788282081876) 1099511627776 := root129_rdn_cert (788282081876 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F04LogDown = N3.frac (197070520469) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788282081876 : Int) * 274877906944 = (197070520469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK)) = q11EdgeS004G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F04LogUp_exact : rup (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK) = q11EdgeS004G000082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogArgument = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2900285455735220710591886414445697600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2079325947381345766678231484041609904687561 : Int) * 1 * (2900285455735220710591886414445697600000000 : Int) = (2079325947381345766678231484041609904687561 : Int) * 45316960245862823602998225225714025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK) = N3.frac (2079325947381345766678231484041609904687561) (2900285455735220710591886414445697600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2900285455735220710591886414445697600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788282081877 : Int)-1) * 2900285455735220710591886414445697600000000 < (2079325947381345766678231484041609904687561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493582574144692470147208939487710209294335 rfl
  have hInt18 : (2079325947381345766678231484041609904687561 : Int) * 1099511627776 ≤ (788282081877 : Int) * 2900285455735220710591886414445697600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2406702881590528240444677474957987390705664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK)) = N3.frac (788282081877) 1099511627776 := root129_rup_cert (788282081877 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F04LogUp = N3.frac (788282081877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788282081877 : Int) * 1099511627776 = (788282081877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082F04LogArgument / pow2z q11EdgeS004G000082F04LogK)) = q11EdgeS004G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F04LogY_exact : logCoordinate q11EdgeS004G000082F04LogDown = q11EdgeS004G000082F04LogY := by
  have hBridge1 : q11EdgeS004G000082F04LogDown = N3.frac (197070520469) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((197070520469 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-77807386475 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082F04LogDown - (1 : Rat)) = N3.frac (-77807386475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((197070520469 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (471948427413 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082F04LogDown + (1 : Rat)) = N3.frac (471948427413) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-77807386475 : Int) * 274877906944 * (471948427413 : Int) = (-77807386475 : Int) * 274877906944 * (471948427413 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082F04LogDown - (1 : Rat)) / (q11EdgeS004G000082F04LogDown + (1 : Rat))) = N3.frac (-77807386475) (471948427413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082F04LogDown = ((q11EdgeS004G000082F04LogDown - (1 : Rat)) / (q11EdgeS004G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082F04LogDown = N3.frac (-77807386475) (471948427413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt23 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-77807386475 : Int) * 471948427413 = (-77807386475 : Int) * 471948427413 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082F04LogDown = q11EdgeS004G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082F04LogH0 : Rat := ((6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964 : Rat) / 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339)
def q11EdgeS004G000082F04LogH1 : Rat := ((9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777 : Rat) / 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331)
def q11EdgeS004G000082F04LogH2 : Rat := ((123962241764623258441307717379937950983427151232855435571996818504184224 : Rat) / 607756971593346642075004859482248968533201187500473184469581931589780495)
def q11EdgeS004G000082F04LogH3 : Rat := ((557514426746702445201140712252478375197414564871 : Rat) / 3820048689831184971255502935121974239935356801597)
def q11EdgeS004G000082F04LogH4 : Rat := ((278286044891585682769876 : Rat) / 2450088499513641028598259)
def q11EdgeS004G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F04LogP1 : Rat := ((6053989390070012925625 : Rat) / 222735318137603729872569)
def q11EdgeS004G000082F04LogP2 : Rat := ((36650787535080287117798120047254571781640625 : Rat) / 49611021945859545081240297858726938180978659761)
def q11EdgeS004G000082F04LogP3 : Rat := ((221883478875086339871094752148407521587678996362557978818603515625 : Rat) / 11050126756242666219545542899677253973330930681826785172174216937996009)
def q11EdgeS004G000082F04LogP4 : Rat := ((1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625 : Rat) / 2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121)
def q11EdgeS004G000082F04LogP5 : Rat := ((8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625 : Rat) / 548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849)
def q11EdgeS004G000082F04LogP6 : Rat := ((49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625 : Rat) / 122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081)
theorem q11EdgeS004G000082F04LogH6_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 6 0 = q11EdgeS004G000082F04LogH6 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082F04LogH5_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 5 1 = q11EdgeS004G000082F04LogH5 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 222735318137603729872569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH6)) = q11EdgeS004G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 5 0 q11EdgeS004G000082F04LogH6 q11EdgeS004G000082F04LogH5 q11EdgeS004G000082F04LogH6_exact hBridge32
theorem q11EdgeS004G000082F04LogH4_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 4 2 = q11EdgeS004G000082F04LogH4 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH4 = N3.frac (278286044891585682769876) (2450088499513641028598259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (1 : Int) * (2450088499513641028598259 : Int) = (6053989390070012925625 : Int) * 222735318137603729872569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH5) = N3.frac (6053989390070012925625) (2450088499513641028598259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2450088499513641028598259 + (6053989390070012925625 : Int) * 9) * (2450088499513641028598259 : Int) = (278286044891585682769876 : Int) * 9 * 2450088499513641028598259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH5)) = N3.frac (278286044891585682769876) (2450088499513641028598259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278286044891585682769876 : Int) * 2450088499513641028598259 = (278286044891585682769876 : Int) * 2450088499513641028598259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH5)) = q11EdgeS004G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 4 1 q11EdgeS004G000082F04LogH5 q11EdgeS004G000082F04LogH4 q11EdgeS004G000082F04LogH5_exact hBridge32
theorem q11EdgeS004G000082F04LogH3_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 3 3 = q11EdgeS004G000082F04LogH3 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH3 = N3.frac (557514426746702445201140712252478375197414564871) (3820048689831184971255502935121974239935356801597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH4 = N3.frac (278286044891585682769876) (2450088499513641028598259) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2450088499513641028598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (545721241404454995893643276445996319990765257371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (278286044891585682769876 : Int) * (545721241404454995893643276445996319990765257371 : Int) = (1684740763178207043928205115211722172378472500 : Int) * 222735318137603729872569 * 2450088499513641028598259 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH4) = N3.frac (1684740763178207043928205115211722172378472500) (545721241404454995893643276445996319990765257371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545721241404454995893643276445996319990765257371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3820048689831184971255502935121974239935356801597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 545721241404454995893643276445996319990765257371 + (1684740763178207043928205115211722172378472500 : Int) * 7) * (3820048689831184971255502935121974239935356801597 : Int) = (557514426746702445201140712252478375197414564871 : Int) * 7 * 545721241404454995893643276445996319990765257371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH4)) = N3.frac (557514426746702445201140712252478375197414564871) (3820048689831184971255502935121974239935356801597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3820048689831184971255502935121974239935356801597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3820048689831184971255502935121974239935356801597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (557514426746702445201140712252478375197414564871 : Int) * 3820048689831184971255502935121974239935356801597 = (557514426746702445201140712252478375197414564871 : Int) * 3820048689831184971255502935121974239935356801597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH4)) = q11EdgeS004G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 3 2 q11EdgeS004G000082F04LogH4 q11EdgeS004G000082F04LogH3 q11EdgeS004G000082F04LogH4_exact hBridge32
theorem q11EdgeS004G000082F04LogH2_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 2 4 = q11EdgeS004G000082F04LogH2 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH2 = N3.frac (123962241764623258441307717379937950983427151232855435571996818504184224) (607756971593346642075004859482248968533201187500473184469581931589780495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH3 = N3.frac (557514426746702445201140712252478375197414564871) (3820048689831184971255502935121974239935356801597) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3820048689831184971255502935121974239935356801597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121551394318669328415000971896449793706640237500094636893916386317956099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (557514426746702445201140712252478375197414564871 : Int) * (121551394318669328415000971896449793706640237500094636893916386317956099 : Int) = (482169489190786005261349096697631455357382746552159735616086437245625 : Int) * 222735318137603729872569 * 3820048689831184971255502935121974239935356801597 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH3) = N3.frac (482169489190786005261349096697631455357382746552159735616086437245625) (121551394318669328415000971896449793706640237500094636893916386317956099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121551394318669328415000971896449793706640237500094636893916386317956099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (607756971593346642075004859482248968533201187500473184469581931589780495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121551394318669328415000971896449793706640237500094636893916386317956099 + (482169489190786005261349096697631455357382746552159735616086437245625 : Int) * 5) * (607756971593346642075004859482248968533201187500473184469581931589780495 : Int) = (123962241764623258441307717379937950983427151232855435571996818504184224 : Int) * 5 * 121551394318669328415000971896449793706640237500094636893916386317956099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH3)) = N3.frac (123962241764623258441307717379937950983427151232855435571996818504184224) (607756971593346642075004859482248968533201187500473184469581931589780495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607756971593346642075004859482248968533201187500473184469581931589780495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607756971593346642075004859482248968533201187500473184469581931589780495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123962241764623258441307717379937950983427151232855435571996818504184224 : Int) * 607756971593346642075004859482248968533201187500473184469581931589780495 = (123962241764623258441307717379937950983427151232855435571996818504184224 : Int) * 607756971593346642075004859482248968533201187500473184469581931589780495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH3)) = q11EdgeS004G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 2 3 q11EdgeS004G000082F04LogH3 q11EdgeS004G000082F04LogH2 q11EdgeS004G000082F04LogH3_exact hBridge32
theorem q11EdgeS004G000082F04LogH1_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 1 5 = q11EdgeS004G000082F04LogH1 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH1 = N3.frac (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777) (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH2 = N3.frac (123962241764623258441307717379937950983427151232855435571996818504184224) (607756971593346642075004859482248968533201187500473184469581931589780495) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (607756971593346642075004859482248968533201187500473184469581931589780495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (123962241764623258441307717379937950983427151232855435571996818504184224 : Int) * (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) = (150093219282464608632775939138531876951333631006189961420713771001033231057610686765242068000 : Int) * 222735318137603729872569 * 607756971593346642075004859482248968533201187500473184469581931589780495 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH2) = N3.frac (150093219282464608632775939138531876951333631006189961420713771001033231057610686765242068000) (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 + (150093219282464608632775939138531876951333631006189961420713771001033231057610686765242068000 : Int) * 3) * (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) = (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777 : Int) * 3 * 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH2)) = N3.frac (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777) (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777 : Int) * 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 = (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777 : Int) * 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH2)) = q11EdgeS004G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 1 4 q11EdgeS004G000082F04LogH2 q11EdgeS004G000082F04LogH1 q11EdgeS004G000082F04LogH2_exact hBridge32
theorem q11EdgeS004G000082F04LogH0_exact : hsum (q11EdgeS004G000082F04LogY ^ 2) 0 6 = q11EdgeS004G000082F04LogH0 := by
  have hBridge1 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt2 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge6 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge8 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F04LogH0 = N3.frac (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964) (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F04LogH1 = N3.frac (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777) (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331) := rfl
  have hInt19 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6053989390070012925625 : Int) * (9174689380495175085573432586719058000153863142075134216397055056555949968473460078020510850777 : Int) * (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) = (55543472166705809759482988964815037789896018600169758787616270519690070721652843702718698348212687979449955574460625 : Int) * 222735318137603729872569 * 27073788483638131430821969942741578369607588533206832764929023856664750212247548173765806348331 := rfl
  have hBridge23 : ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH1) = N3.frac (55543472166705809759482988964815037789896018600169758787616270519690070721652843702718698348212687979449955574460625) (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 + (55543472166705809759482988964815037789896018600169758787616270519690070721652843702718698348212687979449955574460625 : Int) * 1) * (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) = (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964 : Int) * 1 * 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH1)) = N3.frac (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964) (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964 : Int) * 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 = (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964 : Int) * 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F04LogY ^ 2) * q11EdgeS004G000082F04LogH1)) = q11EdgeS004G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 0 5 q11EdgeS004G000082F04LogH1 q11EdgeS004G000082F04LogH0 q11EdgeS004G000082F04LogH1_exact hBridge32
theorem q11EdgeS004G000082F04LogP0_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F04LogP0 := by
  have hBridge1 : q11EdgeS004G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082F04LogP1_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F04LogP1 := by
  have hBridge1 : q11EdgeS004G000082F04LogP1 = N3.frac (6053989390070012925625) (222735318137603729872569) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6053989390070012925625 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 1 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP0 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6053989390070012925625 : Int) * 222735318137603729872569 = (6053989390070012925625 : Int) * 222735318137603729872569 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP0 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 0 q11EdgeS004G000082F04LogP0 q11EdgeS004G000082F04LogP1 q11EdgeS004G000082F04LogP0_exact hBridge19
theorem q11EdgeS004G000082F04LogP2_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F04LogP2 := by
  have hBridge1 : q11EdgeS004G000082F04LogP2 = N3.frac (36650787535080287117798120047254571781640625) (49611021945859545081240297858726938180978659761) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP1 = N3.frac (6053989390070012925625) (222735318137603729872569) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49611021945859545081240297858726938180978659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6053989390070012925625 : Int) * (6053989390070012925625 : Int) * (49611021945859545081240297858726938180978659761 : Int) = (36650787535080287117798120047254571781640625 : Int) * 222735318137603729872569 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP1 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (36650787535080287117798120047254571781640625) (49611021945859545081240297858726938180978659761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49611021945859545081240297858726938180978659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49611021945859545081240297858726938180978659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36650787535080287117798120047254571781640625 : Int) * 49611021945859545081240297858726938180978659761 = (36650787535080287117798120047254571781640625 : Int) * 49611021945859545081240297858726938180978659761 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP1 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 1 q11EdgeS004G000082F04LogP1 q11EdgeS004G000082F04LogP2 q11EdgeS004G000082F04LogP1_exact hBridge19
theorem q11EdgeS004G000082F04LogP3_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F04LogP3 := by
  have hBridge1 : q11EdgeS004G000082F04LogP3 = N3.frac (221883478875086339871094752148407521587678996362557978818603515625) (11050126756242666219545542899677253973330930681826785172174216937996009) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP2 = N3.frac (36650787535080287117798120047254571781640625) (49611021945859545081240297858726938180978659761) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (49611021945859545081240297858726938180978659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11050126756242666219545542899677253973330930681826785172174216937996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36650787535080287117798120047254571781640625 : Int) * (6053989390070012925625 : Int) * (11050126756242666219545542899677253973330930681826785172174216937996009 : Int) = (221883478875086339871094752148407521587678996362557978818603515625 : Int) * 49611021945859545081240297858726938180978659761 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP2 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (221883478875086339871094752148407521587678996362557978818603515625) (11050126756242666219545542899677253973330930681826785172174216937996009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11050126756242666219545542899677253973330930681826785172174216937996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11050126756242666219545542899677253973330930681826785172174216937996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221883478875086339871094752148407521587678996362557978818603515625 : Int) * 11050126756242666219545542899677253973330930681826785172174216937996009 = (221883478875086339871094752148407521587678996362557978818603515625 : Int) * 11050126756242666219545542899677253973330930681826785172174216937996009 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP2 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 2 q11EdgeS004G000082F04LogP2 q11EdgeS004G000082F04LogP3 q11EdgeS004G000082F04LogP2_exact hBridge19
theorem q11EdgeS004G000082F04LogP4_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F04LogP4 := by
  have hBridge1 : q11EdgeS004G000082F04LogP4 = N3.frac (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625) (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP3 = N3.frac (221883478875086339871094752148407521587678996362557978818603515625) (11050126756242666219545542899677253973330930681826785172174216937996009) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (11050126756242666219545542899677253973330930681826785172174216937996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221883478875086339871094752148407521587678996362557978818603515625 : Int) * (6053989390070012925625 : Int) * (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 : Int) = (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625 : Int) * 11050126756242666219545542899677253973330930681826785172174216937996009 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP3 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625) (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625 : Int) * 2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 = (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625 : Int) * 2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP3 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 3 q11EdgeS004G000082F04LogP3 q11EdgeS004G000082F04LogP4 q11EdgeS004G000082F04LogP3_exact hBridge19
theorem q11EdgeS004G000082F04LogP5_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F04LogP5 := by
  have hBridge1 : q11EdgeS004G000082F04LogP5 = N3.frac (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625) (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP4 = N3.frac (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625) (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1343280226941596548417439275769987270057498863475883348516376835516226432055816650390625 : Int) * (6053989390070012925625 : Int) * (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 : Int) = (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625 : Int) * 2461253498512557402801997267521961669964326230291530251357183986969522746567958924887800577121 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP4 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625) (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625 : Int) * 548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 = (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625 : Int) * 548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP4 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 4 q11EdgeS004G000082F04LogP4 q11EdgeS004G000082F04LogP5 q11EdgeS004G000082F04LogP4_exact hBridge19
theorem q11EdgeS004G000082F04LogP6_exact : (q11EdgeS004G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F04LogP6 := by
  have hBridge1 : q11EdgeS004G000082F04LogP6 = N3.frac (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625) (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081) := rfl
  have hBridge2 : q11EdgeS004G000082F04LogP5 = N3.frac (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625) (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849) := rfl
  have hBridge3 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hInt4 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge8 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge10 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge9.trans hBridge8
  have hInt11 : (548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8132204241795264632402193786843893900830600792765788770197876653317863037982940308918366112461185455322265625 : Int) * (6053989390070012925625 : Int) * (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 : Int) = (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625 : Int) * 548208081008484661663594308312348777607683720466254381902391801064470592707628153349904969299079076628624945986893849 * 222735318137603729872569 := rfl
  have hBridge15 : (q11EdgeS004G000082F04LogP5 * (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625) (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625 : Int) * 122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 = (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625 : Int) * 122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 := rfl
  have hBridge19 : (q11EdgeS004G000082F04LogP5 * (q11EdgeS004G000082F04LogY ^ 2)) = q11EdgeS004G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04LogY ^ 2) 5 q11EdgeS004G000082F04LogP5 q11EdgeS004G000082F04LogP6 q11EdgeS004G000082F04LogP5_exact hBridge19
def q11EdgeS004G000082F04LogPositive : QI := ⟨((4206860895449 : Rat) / 1099511627776), ((525857611969 : Rat) / 137438953472)⟩
theorem q11EdgeS004G000082F04LogPositive_exact : logPos q11EdgeS004G000082F04LogArgument q11EdgeS004G000082F04LogK = q11EdgeS004G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082F04LogArgument q11EdgeS004G000082F04LogK q11EdgeS004G000082F04LogDown q11EdgeS004G000082F04LogUp q11EdgeS004G000082F04LogY q11EdgeS004G000082F04LogH0 q11EdgeS004G000082F04LogP6 q11EdgeS004G000082F04LogPositive
    q11EdgeS004G000082F04LogDown_exact q11EdgeS004G000082F04LogUp_exact q11EdgeS004G000082F04LogY_exact q11EdgeS004G000082F04LogH0_exact q11EdgeS004G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04LogDown = N3.frac (197070520469) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G000082F04LogUp = N3.frac (788282081877) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F04LogY = N3.frac (-77807386475) (471948427413) := rfl
  have hBridge7 : q11EdgeS004G000082F04LogH0 = N3.frac (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964) (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339) := rfl
  have hBridge8 : q11EdgeS004G000082F04LogP6 = N3.frac (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625) (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (197070520469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197070520468 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (471948427413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471948427412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-77807386475 : Int) * 1 < (0 : Int) * 471948427413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77807386474 rfl
  have hBridge16 : q11EdgeS004G000082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082F04LogY) = N3.frac (77807386475) (471948427413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-77807386475) (471948427413))
  have hInt18 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-77807386475 : Int) * (6085832363260037088059020380400651591474416943728967959713926082228866590505562530551673360638082530894324361430292964 : Int) * (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) = (-473522710710236296633441806347735013719673774216008137694353677119564052208681869451913044129129340084240822973814388422421261900 : Int) * 471948427413 * 6030288891093331278299537391435836553684520925128798200926309811709176519783909686848954662289869842914874405855832339 := rfl
  have hBridge22 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0) = N3.frac (-473522710710236296633441806347735013719673774216008137694353677119564052208681869451913044129129340084240822973814388422421261900) (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-473522710710236296633441806347735013719673774216008137694353677119564052208681869451913044129129340084240822973814388422421261900 : Int) * (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) = (-947045421420472593266883612695470027439347548432016275388707354239128104417363738903826088258258680168481645947628776844842523800 : Int) * 1 * 2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) = N3.frac (-947045421420472593266883612695470027439347548432016275388707354239128104417363738903826088258258680168481645947628776844842523800) (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57627404941026239716382540613055325091519110455974412871243508727057674333890678218069166698779528396840232560349675686689002879223511192379812748884453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77807386475 : Int) * (49232278197710886047553252777462423020599308033893917948787070666927375284083555085557346970842679624171580487494528293609619140625 : Int) * (57627404941026239716382540613055325091519110455974412871243508727057674333890678218069166698779528396840232560349675686689002879223511192379812748884453 : Int) = (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 471948427413 * 122105301329030068506814034406647421417454423278681117539031880666565941576067472192577729861243770951580171613427296814241801244400899928081 := rfl
  have hBridge32 : ((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) = N3.frac (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875) (57627404941026239716382540613055325091519110455974412871243508727057674333890678218069166698779528396840232560349675686689002879223511192379812748884453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (471948427413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-77807386475 : Int) * (-77807386475 : Int) * (222735318137603729872569 : Int) = (6053989390070012925625 : Int) * 471948427413 * 471948427413 := rfl
  have hBridge37 : (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) = N3.frac (6053989390070012925625) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082F04LogY ^ 2) = (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogY) := pow_two q11EdgeS004G000082F04LogY
  have hBridge39 : (q11EdgeS004G000082F04LogY ^ 2) = N3.frac (6053989390070012925625) (222735318137603729872569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 222735318137603729872569 - (6053989390070012925625 : Int) * 1) * (222735318137603729872569 : Int) = (216681328747533716946944 : Int) * 1 * 222735318137603729872569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2)) = N3.frac (216681328747533716946944) (222735318137603729872569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (57627404941026239716382540613055325091519110455974412871243508727057674333890678218069166698779528396840232560349675686689002879223511192379812748884453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (222735318137603729872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (56061080834874789343456424474475190158057088537339672480441588107972116401836909374102869533892959270243461182397336467669039518362373524668729239011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (216681328747533716946944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 222735318137603729872569 * (56061080834874789343456424474475190158057088537339672480441588107972116401836909374102869533892959270243461182397336467669039518362373524668729239011328 : Int) = (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 57627404941026239716382540613055325091519110455974412871243508727057674333890678218069166698779528396840232560349675686689002879223511192379812748884453 * (216681328747533716946944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))) = N3.frac (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875) (56061080834874789343456424474475190158057088537339672480441588107972116401836909374102869533892959270243461182397336467669039518362373524668729239011328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (56061080834874789343456424474475190158057088537339672480441588107972116401836909374102869533892959270243461182397336467669039518362373524668729239011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * (28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 : Int) = (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 1 * 56061080834874789343456424474475190158057088537339672480441588107972116401836909374102869533892959270243461182397336467669039518362373524668729239011328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2)))) = N3.frac (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875) (28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G000082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G000082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((788282081877 : Int) * 274877906944 - (197070520469 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788282081876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (197070520469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (788282081876 : Int) = (1 : Int) * 1099511627776 * (197070520469 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) / q11EdgeS004G000082F04LogDown) = N3.frac (1) (788282081876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-947045421420472593266883612695470027439347548432016275388707354239128104417363738903826088258258680168481645947628776844842523800 : Int) * 28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 - (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007) * (308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304 : Int) = (-102603530190964999808865608722598368450003039078515885423038046370979203543444758460592150684408868318105614720761345223845658686999204057571334057149225 : Int) * 2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 * 28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) = N3.frac (-102603530190964999808865608722598368450003039078515885423038046370979203543444758460592150684408868318105614720761345223845658686999204057571334057149225) (308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-102603530190964999808865608722598368450003039078515885423038046370979203543444758460592150684408868318105614720761345223845658686999204057571334057149225 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304) * (147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000 : Int) = (562538916475126404685526745673092401057737044117465442232387101452427064590616050927416716793486019709023576589235752741676120527588353142712209715284945690524715965379 : Int) * 308335944591811341389010334609613545869313986955368198642428734593846640210103001557565782436411275986339036503185350572179717350993054385678010814562304 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogK : Rat) * L2.lo)) = N3.frac (562538916475126404685526745673092401057737044117465442232387101452427064590616050927416716793486019709023576589235752741676120527588353142712209715284945690524715965379) (147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-947045421420472593266883612695470027439347548432016275388707354239128104417363738903826088258258680168481645947628776844842523800 : Int) * 28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 + (3830634896774007371016661166999385917753707246310756472993214864864754289486052086733912186536026929942525914702055667388705909252166748046875 : Int) * 2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007) * (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) = (-34201176702230344026612482186743940925338849629311442001400467988376158838806721363966334925420933404771007420675258366800144668149224684674555200039325 : Int) * 2845985358997581319004911724653535275603511201534828225405795515533377992213240459289181440130638565924128315870062790785239509007 * 28030540417437394671728212237237595079028544268669836240220794053986058200918454687051434766946479635121730591198668233834519759181186762334364619505664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) = N3.frac (-34201176702230344026612482186743940925338849629311442001400467988376158838806721363966334925420933404771007420675258366800144668149224684674555200039325) (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788282081876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34201176702230344026612482186743940925338849629311442001400467988376158838806721363966334925420933404771007420675258366800144668149224684674555200039325 : Int) * 788282081876 + (1 : Int) * 102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768) * (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) = (-34201176702099960943500061588256190108050808125956781443817942631223139019413875300254740147492068832056647158187360008037803575115741016933625467398557 : Int) * 102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 * 788282081876 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) / q11EdgeS004G000082F04LogDown)) = N3.frac (-34201176702099960943500061588256190108050808125956781443817942631223139019413875300254740147492068832056647158187360008037803575115741016933625467398557) (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34201176702099960943500061588256190108050808125956781443817942631223139019413875300254740147492068832056647158187360008037803575115741016933625467398557 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768) * (49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000 : Int) = (187512972171832626155102606672795254586095815380944269414796062625917167510572646045990758345935515250539665163689719866015409103607187760694620130521260380918082746047 : Int) * 102778648197270447129670111536537848623104662318456066214142911531282213403367667185855260812137091995446345501061783524059905783664351461892670271520768 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) / q11EdgeS004G000082F04LogDown)) + ((q11EdgeS004G000082F04LogK : Rat) * L2.hi)) = N3.frac (187512972171832626155102606672795254586095815380944269414796062625917167510572646045990758345935515250539665163689719866015409103607187760694620130521260380918082746047) (49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4206860895449 : Int) * 147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000 ≤ (562538916475126404685526745673092401057737044117465442232387101452427064590616050927416716793486019709023576589235752741676120527588353142712209715284945690524715965379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93268595766310408548680522426085227669958384760304099217202621556999601991643745490131974135453180190201571405403080411070833779265931525604468208586790653919550767104 rfl
  have hInt115 : (562538916475126404685526745673092401057737044117465442232387101452427064590616050927416716793486019709023576589235752741676120527588353142712209715284945690524715965379 : Int) * 1099511627776 < ((4206860895449 : Int)+1) * 147026035591035528845315139107519886908204072454151248284544341370509452920009136942656413286405218117875593425362277303781374621864821617926602752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53757439824725120296634616681434659238245687693847149067341719813509850928365391452524439150952037927674022019959196892710540842598890092322134543413209346080449232895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogK : Rat) * L2.lo))) = N3.frac (4206860895449) 1099511627776 := root129_rdn_cert (4206860895449 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4206860895752 : Int)-1) * 49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000 < (187512972171832626155102606672795254586095815380944269414796062625917167510572646045990758345935515250539665163689719866015409103607187760694620130521260380918082746047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26770232865591035858362406362005054478402783950506401291247119065458280697460761101711152607921952382406626789723492869593920846160421271721345214378969419196999401471 rfl
  have hInt119 : (187512972171832626155102606672795254586095815380944269414796062625917167510572646045990758345935515250539665163689719866015409103607187760694620130521260380918082746047 : Int) * 1099511627776 ≤ (4206860895752 : Int) * 49008678530345176281771713035839962302734690818050416094848113790169817640003045647552137762135072705958531141787425767927124873954940539308867584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22238445664754140423409306673834907824331906867544014803600994724711536942542284545840985154213120323551904352063932898333204027794519267587522369621030580803000598528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) / q11EdgeS004G000082F04LogDown)) + ((q11EdgeS004G000082F04LogK : Rat) * L2.hi))) = N3.frac (4206860895752) 1099511627776 := root129_rup_cert (4206860895752 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082F04LogPositive.lo = N3.frac (4206860895449) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082F04LogPositive.hi = N3.frac (525857611969) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4206860895449 : Int) * 1099511627776 = (4206860895449 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogK : Rat) * L2.lo))) = q11EdgeS004G000082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4206860895752 : Int) * 137438953472 = (525857611969 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082F04LogY * q11EdgeS004G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F04LogY) * q11EdgeS004G000082F04LogP6) / ((1 : Rat) - (q11EdgeS004G000082F04LogY ^ 2))))) + ((q11EdgeS004G000082F04LogUp - q11EdgeS004G000082F04LogDown) / q11EdgeS004G000082F04LogDown)) + ((q11EdgeS004G000082F04LogK : Rat) * L2.hi))) = q11EdgeS004G000082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082F04LogValue : QI := ⟨((4206860895449 : Rat) / 1099511627776), ((525857611969 : Rat) / 137438953472)⟩
theorem q11EdgeS004G000082F04LogValue_exact : logI q11EdgeS004G000082F04LogArgument = q11EdgeS004G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082F04LogArgument q11EdgeS004G000082F04LogK q11EdgeS004G000082F04LogPositive q11EdgeS004G000082F04LogValue q11EdgeS004G000082F04LogK_exact q11EdgeS004G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04LogArgument = N3.frac (2079325947381345766678231484041609904687561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (2079325947381345766678231484041609904687561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079325947381345766678231484041609904687560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F04LogPositive.lo = N3.frac (4206860895449) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082F04LogPositive.hi = N3.frac (525857611969) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G000082F04LogValue.lo = N3.frac (4206860895449) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082F04LogValue.hi = N3.frac (525857611969) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4206860895449 : Int) * 1099511627776 = (4206860895449 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082F04LogPositive.lo = q11EdgeS004G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (525857611969 : Int) * 137438953472 = (525857611969 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G000082F04LogPositive.hi = q11EdgeS004G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082F04AtanMagnitude : Rat := ((1437295880114698175581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082F04AtanReduced : Rat := ((116217470230000000000 : Rat) / 1437295880114698175581)
def q11EdgeS004G000082F04AtanRatio : Rat := ((116217470230000000000 : Rat) / 1437295880114698175581)
def q11EdgeS004G000082F04AtanDown : Rat := ((22226192539 : Rat) / 274877906944)
def q11EdgeS004G000082F04AtanUp : Rat := ((88904770157 : Rat) / 1099511627776)
def q11EdgeS004G000082F04AtanIndex : Nat := 0
theorem q11EdgeS004G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082F04AtanArgument = q11EdgeS004G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082F04AtanArgument = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (1437295880114698175581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437295880114698175581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082F04AtanMagnitude = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437295880114698175581 : Int) * 116217470230000000000 = (1437295880114698175581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082F04AtanArgument = q11EdgeS004G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082F04AtanMagnitude = q11EdgeS004G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G000082F04AtanMagnitude = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (1437295880114698175581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321078409884698175580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (1437295880114698175581 : Int) = (116217470230000000000 : Int) * 1 * (1437295880114698175581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082F04AtanMagnitude) = N3.frac (116217470230000000000) (1437295880114698175581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082F04AtanReduced = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hInt14 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 1437295880114698175581 = (116217470230000000000 : Int) * 1437295880114698175581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082F04AtanMagnitude) = q11EdgeS004G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082F04AtanIndex_exact : atIdx q11EdgeS004G000082F04AtanReduced = q11EdgeS004G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G000082F04AtanReduced = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1437295880114698175581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437295880114698175580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (116217470230000000000 : Int) * 8 < (1 : Int) * 1437295880114698175581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507556118274698175580 rfl
  have hBridge13 : q11EdgeS004G000082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G000082F04AtanIndex]
theorem q11EdgeS004G000082F04AtanRatio_exact : (q11EdgeS004G000082F04AtanReduced - (q11EdgeS004G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082F04AtanReduced * ((q11EdgeS004G000082F04AtanIndex : Rat) / 4)) = q11EdgeS004G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G000082F04AtanReduced = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G000082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G000082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G000082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 1 - (0 : Int) * 1437295880114698175581) * (1437295880114698175581 : Int) = (116217470230000000000 : Int) * 1437295880114698175581 * 1 := rfl
  have hBridge16 : (q11EdgeS004G000082F04AtanReduced - ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (116217470230000000000) (1437295880114698175581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1437295880114698175581 * 1 := rfl
  have hBridge22 : (q11EdgeS004G000082F04AtanReduced * ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082F04AtanReduced * ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (116217470230000000000 : Int) * 1 * (1437295880114698175581 : Int) = (116217470230000000000 : Int) * 1437295880114698175581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F04AtanReduced - ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F04AtanReduced * ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116217470230000000000) (1437295880114698175581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082F04AtanRatio = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hInt35 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1437295880114698175581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (116217470230000000000 : Int) * 1437295880114698175581 = (116217470230000000000 : Int) * 1437295880114698175581 := rfl
  have hBridge38 : ((q11EdgeS004G000082F04AtanReduced - ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F04AtanReduced * ((q11EdgeS004G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082F04AtanDown_exact : rdn q11EdgeS004G000082F04AtanRatio = q11EdgeS004G000082F04AtanDown := by
  have hBridge1 : q11EdgeS004G000082F04AtanRatio = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hInt2 : 0 < (1437295880114698175581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88904770156 : Int) * 1437295880114698175581 ≤ (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833148891138663239364 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 < ((88904770156 : Int)+1) * 1437295880114698175581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604146988976034936216 rfl
  have hBridge5 : (rdn q11EdgeS004G000082F04AtanRatio) = N3.frac (88904770156) 1099511627776 := root129_rdn_cert (88904770156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88904770156 : Int) * 274877906944 = (22226192539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082F04AtanRatio) = q11EdgeS004G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082F04AtanUp_exact : rup q11EdgeS004G000082F04AtanRatio = q11EdgeS004G000082F04AtanUp := by
  have hBridge1 : q11EdgeS004G000082F04AtanRatio = N3.frac (116217470230000000000) (1437295880114698175581) := rfl
  have hInt2 : 0 < (1437295880114698175581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88904770157 : Int)-1) * 1437295880114698175581 < (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833148891138663239363 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 ≤ (88904770157 : Int) * 1437295880114698175581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604146988976034936217 rfl
  have hBridge5 : (rup q11EdgeS004G000082F04AtanRatio) = N3.frac (88904770157) 1099511627776 := root129_rup_cert (88904770157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F04AtanUp = N3.frac (88904770157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88904770157 : Int) * 1099511627776 = (88904770157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082F04AtanRatio) = q11EdgeS004G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082F04AtanH0 : Rat := ((8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G000082F04AtanH1 : Rat := ((37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G000082F04AtanH2 : Rat := ((297542919942603387638989018286923852427852509032406639441232337244377133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G000082F04AtanH3 : Rat := ((562331369638405520387966378464171041432951568975 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G000082F04AtanH4 : Rat := ((826690468272031264211807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F04AtanP1 : Rat := ((494003634780699266521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G000082F04AtanP2 : Rat := ((244039591176542506054508419374427391443441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G000082F04AtanP3 : Rat := ((120556445071607863380005599152097062693034889628859740156338761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G000082F04AtanP4 : Rat := ((59555322061614002974481773184389614846000378328896514222240065122697794581501920481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G000082F04AtanP5 : Rat := ((29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G000082F04AtanP6 : Rat := ((14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G000082F04AtanH6_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 6 0 = q11EdgeS004G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082F04AtanH5_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 5 1 = q11EdgeS004G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-494003634780699266521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH6)) = q11EdgeS004G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 5 0 q11EdgeS004G000082F04AtanH6 q11EdgeS004G000082F04AtanH5 q11EdgeS004G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ccc21197f92110e6 : q11EdgeS004G000082F04AtanH4 = N3.frac (826690468272031264211807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanH4_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 4 2 = q11EdgeS004G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH4 = N3.frac (826690468272031264211807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ccc21197f92110e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-494003634780699266521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-494003634780699266521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH5) = N3.frac (-494003634780699266521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-494003634780699266521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826690468272031264211807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH5)) = N3.frac (826690468272031264211807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826690468272031264211807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826690468272031264211807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH5)) = q11EdgeS004G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 4 1 q11EdgeS004G000082F04AtanH5 q11EdgeS004G000082F04AtanH4 q11EdgeS004G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95f6ae2f7a261ad2 : q11EdgeS004G000082F04AtanH3 = N3.frac (562331369638405520387966378464171041432951568975) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanH3_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 3 3 = q11EdgeS004G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH3 = N3.frac (562331369638405520387966378464171041432951568975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_95f6ae2f7a261ad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH4 = N3.frac (826690468272031264211807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ccc21197f92110e6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-494003634780699266521 : Int) * (826690468272031264211807 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-408388096164941787302123633975576082088013447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH4) = N3.frac (-408388096164941787302123633975576082088013447) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-408388096164941787302123633975576082088013447 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562331369638405520387966378464171041432951568975 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH4)) = N3.frac (562331369638405520387966378464171041432951568975) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562331369638405520387966378464171041432951568975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562331369638405520387966378464171041432951568975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH4)) = q11EdgeS004G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 3 2 q11EdgeS004G000082F04AtanH4 q11EdgeS004G000082F04AtanH3 q11EdgeS004G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b0ebf53f9f95eb95 : q11EdgeS004G000082F04AtanH2 = N3.frac (297542919942603387638989018286923852427852509032406639441232337244377133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanH2_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 2 4 = q11EdgeS004G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH2 = N3.frac (297542919942603387638989018286923852427852509032406639441232337244377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b0ebf53f9f95eb95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH3 = N3.frac (562331369638405520387966378464171041432951568975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_95f6ae2f7a261ad2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-494003634780699266521 : Int) * (562331369638405520387966378464171041432951568975 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-277793740552581280855768999589962496287229664944645645848898639785975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH3) = N3.frac (-277793740552581280855768999589962496287229664944645645848898639785975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-277793740552581280855768999589962496287229664944645645848898639785975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297542919942603387638989018286923852427852509032406639441232337244377133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH3)) = N3.frac (297542919942603387638989018286923852427852509032406639441232337244377133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297542919942603387638989018286923852427852509032406639441232337244377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297542919942603387638989018286923852427852509032406639441232337244377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH3)) = q11EdgeS004G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 2 3 q11EdgeS004G000082F04AtanH3 q11EdgeS004G000082F04AtanH2 q11EdgeS004G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2dc6a22aa00ce2ca : q11EdgeS004G000082F04AtanH1 = N3.frac (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanH1_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 1 5 = q11EdgeS004G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH1 = N3.frac (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2dc6a22aa00ce2ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH2 = N3.frac (297542919942603387638989018286923852427852509032406639441232337244377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b0ebf53f9f95eb95
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-494003634780699266521 : Int) * (297542919942603387638989018286923852427852509032406639441232337244377133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-146987283954908684272078343268801402299214169793830802522465894868216444739533060064604864293 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH2) = N3.frac (-146987283954908684272078343268801402299214169793830802522465894868216444739533060064604864293) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-146987283954908684272078343268801402299214169793830802522465894868216444739533060064604864293 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH2)) = N3.frac (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH2)) = q11EdgeS004G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 1 4 q11EdgeS004G000082F04AtanH2 q11EdgeS004G000082F04AtanH1 q11EdgeS004G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_426480cd695725e7 : q11EdgeS004G000082F04AtanH0 = N3.frac (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanH0_exact : hsum (-q11EdgeS004G000082F04AtanDown ^ 2) 0 6 = q11EdgeS004G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge8 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (-494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F04AtanH0 = N3.frac (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_426480cd695725e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F04AtanH1 = N3.frac (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2dc6a22aa00ce2ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-494003634780699266521 : Int) * (37497437558706394189968797978536507013931921745152671109233409609200749974886929270204578644187 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-18523870448963269067380151369710224984268336497507064647436775923298160675610530557019364624825891342690651540363427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH1) = N3.frac (-18523870448963269067380151369710224984268336497507064647436775923298160675610530557019364624825891342690651540363427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-18523870448963269067380151369710224984268336497507064647436775923298160675610530557019364624825891342690651540363427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH1)) = N3.frac (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F04AtanDown ^ 2)) * q11EdgeS004G000082F04AtanH1)) = q11EdgeS004G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F04AtanDown ^ 2) 0 5 q11EdgeS004G000082F04AtanH1 q11EdgeS004G000082F04AtanH0 q11EdgeS004G000082F04AtanH1_exact hBridge33
theorem q11EdgeS004G000082F04AtanP0_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b93b3e3c3fe5b395 : q11EdgeS004G000082F04AtanP1 = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP1_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP1 = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b93b3e3c3fe5b395
  have hBridge2 : q11EdgeS004G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP0 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (494003634780699266521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (494003634780699266521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP0 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 0 q11EdgeS004G000082F04AtanP0 q11EdgeS004G000082F04AtanP1 q11EdgeS004G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ddec38e548d08f24 : q11EdgeS004G000082F04AtanP2 = N3.frac (244039591176542506054508419374427391443441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP2_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP2 = N3.frac (244039591176542506054508419374427391443441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ddec38e548d08f24
  have hBridge2 : q11EdgeS004G000082F04AtanP1 = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b93b3e3c3fe5b395
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (494003634780699266521 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (244039591176542506054508419374427391443441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP1 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (244039591176542506054508419374427391443441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244039591176542506054508419374427391443441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (244039591176542506054508419374427391443441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP1 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 1 q11EdgeS004G000082F04AtanP1 q11EdgeS004G000082F04AtanP2 q11EdgeS004G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fef8ed296666cf08 : q11EdgeS004G000082F04AtanP3 = N3.frac (120556445071607863380005599152097062693034889628859740156338761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP3_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP3 = N3.frac (120556445071607863380005599152097062693034889628859740156338761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fef8ed296666cf08
  have hBridge2 : q11EdgeS004G000082F04AtanP2 = N3.frac (244039591176542506054508419374427391443441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ddec38e548d08f24
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244039591176542506054508419374427391443441 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (120556445071607863380005599152097062693034889628859740156338761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP2 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (120556445071607863380005599152097062693034889628859740156338761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120556445071607863380005599152097062693034889628859740156338761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (120556445071607863380005599152097062693034889628859740156338761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP2 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 2 q11EdgeS004G000082F04AtanP2 q11EdgeS004G000082F04AtanP3 q11EdgeS004G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0635cad9ce41fae : q11EdgeS004G000082F04AtanP4 = N3.frac (59555322061614002974481773184389614846000378328896514222240065122697794581501920481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP4_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP4 = N3.frac (59555322061614002974481773184389614846000378328896514222240065122697794581501920481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c0635cad9ce41fae
  have hBridge2 : q11EdgeS004G000082F04AtanP3 = N3.frac (120556445071607863380005599152097062693034889628859740156338761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fef8ed296666cf08
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120556445071607863380005599152097062693034889628859740156338761 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (59555322061614002974481773184389614846000378328896514222240065122697794581501920481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP3 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (59555322061614002974481773184389614846000378328896514222240065122697794581501920481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59555322061614002974481773184389614846000378328896514222240065122697794581501920481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (59555322061614002974481773184389614846000378328896514222240065122697794581501920481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP3 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 3 q11EdgeS004G000082F04AtanP3 q11EdgeS004G000082F04AtanP4 q11EdgeS004G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2a9cf28b23d5db5f : q11EdgeS004G000082F04AtanP5 = N3.frac (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP5_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP5 = N3.frac (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a9cf28b23d5db5f
  have hBridge2 : q11EdgeS004G000082F04AtanP4 = N3.frac (59555322061614002974481773184389614846000378328896514222240065122697794581501920481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c0635cad9ce41fae
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59555322061614002974481773184389614846000378328896514222240065122697794581501920481 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP4 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP4 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 4 q11EdgeS004G000082F04AtanP4 q11EdgeS004G000082F04AtanP5 q11EdgeS004G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a8806a8a4bb34ee5 : q11EdgeS004G000082F04AtanP6 = N3.frac (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanP6_exact : (q11EdgeS004G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G000082F04AtanP6 = N3.frac (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a8806a8a4bb34ee5
  have hBridge2 : q11EdgeS004G000082F04AtanP5 = N3.frac (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a9cf28b23d5db5f
  have hBridge3 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22226192539 : Int) * (22226192539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (494003634780699266521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F04AtanDown ^ 2) = (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanDown) := pow_two q11EdgeS004G000082F04AtanDown
  have hBridge10 : (q11EdgeS004G000082F04AtanDown ^ 2) = N3.frac (494003634780699266521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29420545568972485625604786911452854410920996057211912967577288143625830033916899994115905428069567516601 : Int) * (494003634780699266521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F04AtanP5 * (q11EdgeS004G000082F04AtanDown ^ 2)) = N3.frac (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F04AtanP5 * (q11EdgeS004G000082F04AtanDown ^ 2)) = q11EdgeS004G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F04AtanDown ^ 2) 5 q11EdgeS004G000082F04AtanP5 q11EdgeS004G000082F04AtanP6 q11EdgeS004G000082F04AtanP5_exact hBridge19
def q11EdgeS004G000082F04AtanSeries : QI := ⟨((185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Rat) / (45045 * 2 ^ 494)), ((185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G000082F04AtanShifted : QI := ⟨((185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Rat) / (45045 * 2 ^ 494)), ((185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G000082F04AtanPositive : QI := ⟨((65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G000082F04AtanValue : QI := ⟨((1638397055087 : Rat) / 1099511627776), ((1638397055089 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0d572e1fe5b1e1b3 : q11EdgeS004G000082F04AtanSeries.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7db43cbd5b00602 : q11EdgeS004G000082F04AtanSeries.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanSeries_exact : atser q11EdgeS004G000082F04AtanRatio = q11EdgeS004G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082F04AtanRatio q11EdgeS004G000082F04AtanDown q11EdgeS004G000082F04AtanUp q11EdgeS004G000082F04AtanH0 q11EdgeS004G000082F04AtanP6 q11EdgeS004G000082F04AtanSeries
    q11EdgeS004G000082F04AtanDown_exact q11EdgeS004G000082F04AtanUp_exact q11EdgeS004G000082F04AtanH0_exact q11EdgeS004G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04AtanDown = N3.frac (22226192539) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G000082F04AtanUp = N3.frac (88904770157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F04AtanH0 = N3.frac (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_426480cd695725e7
  have hBridge7 : q11EdgeS004G000082F04AtanP6 = N3.frac (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a8806a8a4bb34ee5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22226192539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22226192539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22226192539 : Int) * (8514473096457716135341799470317641139678312699262666229380115514433665960464254142477382671198688652119494722610456413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (189244318410004717696313817602008107458797570576460822948695586041863693180888874397730645702844183906322280140134400930005302607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) = N3.frac (189244318410004717696313817602008107458797570576460822948695586041863693180888874397730645702844183906322280140134400930005302607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22226192539 : Int) * (14533856448303603891406004325593219257465645752240178068018977924867151281128247060056572276739088541562963213206088191015121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) = N3.frac (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat)) = N3.frac (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((189244318410004717696313817602008107458797570576460822948695586041863693180888874397730645702844183906322280140134400930005302607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) - ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat))) = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((189244318410004717696313817602008107458797570576460822948695586041863693180888874397730645702844183906322280140134400930005302607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (323032291754182600017979499561301736609274055667257688311434841664087980370796936308378071655172572992147124368092623620516289206382219 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (185885653477247902738247273990122308840462375952749370212314384976505184951388304718489381239740100510150382047737596617049259464532724677342253582727011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) + ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat))) = N3.frac (185885653477247902738247273990122308840462375952749370212314384976505184951388304718489381239740100510150382047737596617049259464532724677342253582727011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88904770157 : Int) * 274877906944 - (22226192539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G000082F04AtanUp - q11EdgeS004G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((185885653477247902738247273990122308840462375952749370212314384976505184951388304718489381239740100510150382047737596617049259464532724677342253582727011 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) + ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F04AtanUp - q11EdgeS004G000082F04AtanDown)) = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082F04AtanSeries.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d572e1fe5b1e1b3
  have hBridge52 : q11EdgeS004G000082F04AtanSeries.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7db43cbd5b00602
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) - ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat))) = q11EdgeS004G000082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanH0) + ((q11EdgeS004G000082F04AtanDown * q11EdgeS004G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F04AtanUp - q11EdgeS004G000082F04AtanDown)) = q11EdgeS004G000082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86509a34a2643532 : q11EdgeS004G000082F04AtanShifted.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd8d439f9848b1f8 : q11EdgeS004G000082F04AtanShifted.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanShifted_exact : atanS q11EdgeS004G000082F04AtanReduced = q11EdgeS004G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082F04AtanReduced q11EdgeS004G000082F04AtanRatio q11EdgeS004G000082F04AtanIndex q11EdgeS004G000082F04AtanSeries q11EdgeS004G000082F04AtanShifted
    q11EdgeS004G000082F04AtanIndex_exact q11EdgeS004G000082F04AtanRatio_exact q11EdgeS004G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04AtanSeries.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d572e1fe5b1e1b3
  have hBridge5 : q11EdgeS004G000082F04AtanSeries.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7db43cbd5b00602
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G000082F04AtanSeries.lo) = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G000082F04AtanSeries.hi) = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G000082F04AtanShifted.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86509a34a2643532
  have hBridge17 : q11EdgeS004G000082F04AtanShifted.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd8d439f9848b1f8
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G000082F04AtanSeries.lo) = q11EdgeS004G000082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G000082F04AtanSeries.hi) = q11EdgeS004G000082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G000082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a0e28b46b09b236 : q11EdgeS004G000082F04AtanPositive.lo = N3.frac (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b25c0f013f3a5b8 : q11EdgeS004G000082F04AtanPositive.hi = N3.frac (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F04AtanPositive_exact : atanP q11EdgeS004G000082F04AtanMagnitude = q11EdgeS004G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082F04AtanMagnitude q11EdgeS004G000082F04AtanReduced q11EdgeS004G000082F04AtanShifted q11EdgeS004G000082F04AtanPositive
    q11EdgeS004G000082F04AtanReduced_exact q11EdgeS004G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04AtanMagnitude = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (1437295880114698175581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321078409884698175580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082F04AtanShifted.lo = N3.frac (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86509a34a2643532
  have hBridge24 : q11EdgeS004G000082F04AtanShifted.hi = N3.frac (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd8d439f9848b1f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (185885653479343291559744593182749143459746546464746795818212640466129487416802186109405733844938710166432076755621407675337532103573752909685354202216291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F04AtanShifted.hi) = N3.frac (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (185885653477245664124465417504704184242530416131714667943108610880725186707935572588785411616971483450113811701806761037477388582651034499458053353949341 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F04AtanShifted.lo) = N3.frac (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082F04AtanPositive.lo = N3.frac (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a0e28b46b09b236
  have hBridge46 : q11EdgeS004G000082F04AtanPositive.hi = N3.frac (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b25c0f013f3a5b8
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F04AtanShifted.hi) = q11EdgeS004G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F04AtanShifted.lo) = q11EdgeS004G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082F04AtanValue_exact : atanI q11EdgeS004G000082F04AtanArgument = q11EdgeS004G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082F04AtanArgument q11EdgeS004G000082F04AtanMagnitude q11EdgeS004G000082F04AtanPositive q11EdgeS004G000082F04AtanValue
    q11EdgeS004G000082F04AtanMagnitude_exact q11EdgeS004G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04AtanArgument = N3.frac (1437295880114698175581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (1437295880114698175581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437295880114698175581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F04AtanPositive.lo = N3.frac (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a0e28b46b09b236
  have hBridge10 : q11EdgeS004G000082F04AtanPositive.hi = N3.frac (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b25c0f013f3a5b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1638397055087 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35275578980044498910913832331881288995664608374342910545703761333849295987388299543026883120226215284437804138519764352853632486744264875178648349851384978296052645888 rfl
  have hInt13 : (65480782974340617251368174646782290753087565054170927598033015214471186502925061170781878385222791452471946283465254560971465736618221034959308818234296684692755102313 : Int) * 1099511627776 < ((1638397055087 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8667909597762960483643682423129078580099642668264472420062090305627225879841807443947863258678470915841697146593911062248071908403716628453176955748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS004G000082F04AtanPositive.lo) = N3.frac (1638397055087) 1099511627776 := root129_rdn_cert (1638397055087 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1638397055089 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35322526355324861113695455240028125439363223231960399466269653976206266993096436860176560595140522129904507072341840010457241350329265117499783605546226466087675887615 rfl
  have hInt17 : (65480782974380626319796189355259038606418997691976285830014009885543527859375034027929080983343106925691088681699931621997966688495959181516996998113077478136207197591 : Int) * 1099511627776 ≤ (1638397055089 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8620962222482598280862059514982242136401027810646983499496197663270254874133670126798185783764164070374994212771835404644463044818716386132041700053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS004G000082F04AtanPositive.hi) = N3.frac (1638397055089) 1099511627776 := root129_rup_cert (1638397055089 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082F04AtanValue.lo = N3.frac (1638397055087) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082F04AtanValue.hi = N3.frac (1638397055089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638397055087 : Int) * 1099511627776 = (1638397055087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082F04AtanPositive.lo) = q11EdgeS004G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638397055089 : Int) * 1099511627776 = (1638397055089 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082F04AtanPositive.hi) = q11EdgeS004G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082F04 : EV := ⟨⟨((7672658678209 : Rat) / 1099511627776), ((3836329339617 : Rat) / 549755813888)⟩, ⟨((4206860895449 : Rat) / 2199023255552), ((525857611969 : Rat) / 274877906944)⟩, ⟨((1638397055087 : Rat) / 1099511627776), ((1638397055089 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082F04AtU_exact : edge q11EdgeS004G000082F04U q11EdgeS004G000082Y = q11EdgeS004G000082F04 := by
  refine q11Edge082_exact q11EdgeS004G000082F04U q11EdgeS004G000082Y q11EdgeS004G000082F04LogArgument q11EdgeS004G000082F04AtanArgument q11EdgeS004G000082F04LogValue q11EdgeS004G000082F04AtanValue q11EdgeS004G000082F04
    q11EdgeS004G000082F04LogArgument_exact q11EdgeS004G000082F04AtanArgument_exact q11EdgeS004G000082F04LogValue_exact q11EdgeS004G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F04U = N3.frac (1437295880114698175581) (212877805902500845000) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (1437295880114698175581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437295880114698175581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082F04LogValue.lo = N3.frac (4206860895449) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082F04LogValue.hi = N3.frac (525857611969) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4206860895449 : Int) * (2199023255552 : Int) = (4206860895449 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) = N3.frac (4206860895449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (525857611969 : Int) * (274877906944 : Int) = (525857611969 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) = N3.frac (525857611969) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082F04AtanValue.lo = N3.frac (1638397055087) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082F04AtanValue.hi = N3.frac (1638397055089) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4206860895449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2007837639897 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (2007837639897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1437295880114698175581 : Int) * (2007837639897 : Int) * (468123245770484169670330941440000 : Int) = (2885856767763177038519046756755157 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (2885856767763177038519046756755157) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1638397055087 : Int) * (365721285758190757554946048 : Int) = (297516189022645457125015625 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.lo) = N3.frac (297516189022645457125015625) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2885856767763177038519046756755157 : Int) * 365721285758190757554946048 + (297516189022645457125015625 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (3266677489712163223639066756755157 : Int) * 468123245770484169670330941440000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.lo)) = N3.frac (3266677489712163223639066756755157) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((525857611969 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (250979705025 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (250979705025) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2340616228852420848351654707200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1437295880114698175581 : Int) * (250979705025 : Int) * (2340616228852420848351654707200 : Int) = (14429283840993388450969001519781 : Int) * 212877805902500845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (14429283840993388450969001519781) (2340616228852420848351654707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1638397055089 : Int) * (365721285758190757554946048 : Int) = (297516189023008636719484375 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.hi) = N3.frac (297516189023008636719484375) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2340616228852420848351654707200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2340616228852420848351654707200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14429283840993388450969001519781 : Int) * 365721285758190757554946048 + (297516189023008636719484375 : Int) * 2340616228852420848351654707200) * (2340616228852420848351654707200 : Int) = (16333387450740643725973701519781 : Int) * 2340616228852420848351654707200 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.hi)) = N3.frac (16333387450740643725973701519781) (2340616228852420848351654707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7672658678209 : Int) * 468123245770484169670330941440000 ≤ (3266677489712163223639066756755157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368160680873523592766733871480832 rfl
  have hInt80 : (3266677489712163223639066756755157 : Int) * 1099511627776 < ((7672658678209 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99962564896960576903597069959167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.lo))) = N3.frac (7672658678209) 1099511627776 := root129_rdn_cert (7672658678209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2340616228852420848351654707200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7672658679234 : Int)-1) * 2340616228852420848351654707200 < (16333387450740643725973701519781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1795586358945857707153037459455 rfl
  have hInt84 : (16333387450740643725973701519781 : Int) * 1099511627776 ≤ (7672658679234 : Int) * 2340616228852420848351654707200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545029869906563141198617247744 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.hi))) = N3.frac (7672658679234) 1099511627776 := root129_rup_cert (7672658679234 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082F04.g.lo = N3.frac (7672658678209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7672658678209 : Int) * 1099511627776 = (7672658678209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.lo))) = q11EdgeS004G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082F04.g.hi = N3.frac (3836329339617) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7672658679234 : Int) * 549755813888 = (3836329339617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F04AtanValue.hi))) = q11EdgeS004G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082F04.l.lo = N3.frac (4206860895449) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4206860895449 : Int) * 2199023255552 = (4206860895449 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.lo) = q11EdgeS004G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082F04.l.hi = N3.frac (525857611969) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (525857611969 : Int) * 274877906944 = (525857611969 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F04LogValue.hi) = q11EdgeS004G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082F04.a.lo = N3.frac (1638397055087) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1638397055087 : Int) * 1099511627776 = (1638397055087 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082F04AtanValue.lo = q11EdgeS004G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082F04.a.hi = N3.frac (1638397055089) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1638397055089 : Int) * 1099511627776 = (1638397055089 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082F04AtanValue.hi = q11EdgeS004G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082F04_exact : edge (q11EdgeS004G000082X + frequencyEdge 4) q11EdgeS004G000082Y = q11EdgeS004G000082F04 := by
  rw [q11EdgeS004G000082F04U_exact]
  exact q11EdgeS004G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
