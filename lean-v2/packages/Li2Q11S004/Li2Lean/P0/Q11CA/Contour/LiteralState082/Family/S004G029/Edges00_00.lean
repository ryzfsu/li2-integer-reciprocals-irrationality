/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P00U : Rat := ((643145983420432495671 : Rat) / 389284149374231645000)
def q11EdgeS004G029082P00LogArgument : Rat := ((539469180281525283586356812602145433740241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082P00AtanArgument : Rat := ((214381994473477498557 : Rat) / 118242887637500000000)
theorem q11EdgeS004G029082P00U_exact : q11EdgeS004G029082X - pinnedEdge 0 = q11EdgeS004G029082P00U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (8 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (643145983420432495671 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 0) = N3.frac (643145983420432495671) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P00U = N3.frac (643145983420432495671) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (643145983420432495671 : Int) * 389284149374231645000 = (643145983420432495671 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 0) = q11EdgeS004G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P00LogArgument_exact : q11EdgeS004G029082P00U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P00LogArgument := by
  have hBridge1 : q11EdgeS004G029082P00U = N3.frac (643145983420432495671) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (643145983420432495671 : Int) * (643145983420432495671 : Int) * (151542148954019096045439534119406025000000 : Int) = (413636755989835230603700562602145433740241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082P00U * q11EdgeS004G029082P00U) = N3.frac (413636755989835230603700562602145433740241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00U ^ 2) = (q11EdgeS004G029082P00U * q11EdgeS004G029082P00U) := pow_two q11EdgeS004G029082P00U
  have hBridge8 : (q11EdgeS004G029082P00U ^ 2) = N3.frac (413636755989835230603700562602145433740241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((413636755989835230603700562602145433740241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P00U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P00LogArgument = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 = (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P00U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P00AtanArgument_exact : q11EdgeS004G029082P00U / q11EdgeS004G029082Y = q11EdgeS004G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P00U = N3.frac (643145983420432495671) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (643145983420432495671 : Int) * 77856829874846329 * (118242887637500000000 : Int) = (214381994473477498557 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P00U / q11EdgeS004G029082Y) = N3.frac (214381994473477498557) (118242887637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P00AtanArgument = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hInt10 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214381994473477498557 : Int) * 118242887637500000000 = (214381994473477498557 : Int) * 118242887637500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P00U / q11EdgeS004G029082Y) = q11EdgeS004G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P00LogK : Int := 2
def q11EdgeS004G029082P00LogDown : Rat := ((489263746621 : Rat) / 549755813888)
def q11EdgeS004G029082P00LogUp : Rat := ((978527493243 : Rat) / 1099511627776)
def q11EdgeS004G029082P00LogY : Rat := ((-60492067267 : Rat) / 1039019560509)
theorem q11EdgeS004G029082P00LogK_exact : logRed q11EdgeS004G029082P00LogArgument = q11EdgeS004G029082P00LogK := by
  have hBridge1 : q11EdgeS004G029082P00LogArgument = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21348053499163387592157038662445607053361 : Int) * 539469180281525283586356812602145433740241 + (-75996130458029805168202658761922416830284 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P00LogArgument.num = (539469180281525283586356812602145433740241 : Int) ∧ q11EdgeS004G029082P00LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (21348053499163387592157038662445607053361) (-75996130458029805168202658761922416830284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 539469180281525283586356812602145433740241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (539469180281525283586356812602145433740241 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 539469180281525283586356812602145433740241 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539469180281525283586356812602145433740241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P00LogArgument / pow2z (2 : Int)) = N3.frac (539469180281525283586356812602145433740241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (539469180281525283586356812602145433740241 : Int) * 3 ≤ (4 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806266842419729685967962108104060098779277 rfl
  have hBridge42 : (q11EdgeS004G029082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt45 : (2 : Int) * 606168595816076384181758136477624100000000 ≤ (539469180281525283586356812602145433740241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406070349212423082395554164851188101220723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 539469180281525283586356812602145433740241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G029082P00LogDown_exact : rdn (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK) = q11EdgeS004G029082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogArgument = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539469180281525283586356812602145433740241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK) = N3.frac (539469180281525283586356812602145433740241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (978527493242 : Int) * 606168595816076384181758136477624100000000 ≤ (539469180281525283586356812602145433740241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395952998764063497945085924651601664534016 rfl
  have hInt18 : (539469180281525283586356812602145433740241 : Int) * 1099511627776 < ((978527493242 : Int)+1) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210215597052012886236672211826022435465983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK)) = N3.frac (978527493242) 1099511627776 := root129_rdn_cert (978527493242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P00LogDown = N3.frac (489263746621) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978527493242 : Int) * 549755813888 = (489263746621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK)) = q11EdgeS004G029082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P00LogUp_exact : rup (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK) = q11EdgeS004G029082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogArgument = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539469180281525283586356812602145433740241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (539469180281525283586356812602145433740241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK) = N3.frac (539469180281525283586356812602145433740241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((978527493243 : Int)-1) * 606168595816076384181758136477624100000000 < (539469180281525283586356812602145433740241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395952998764063497945085924651601664534015 rfl
  have hInt18 : (539469180281525283586356812602145433740241 : Int) * 1099511627776 ≤ (978527493243 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210215597052012886236672211826022435465984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK)) = N3.frac (978527493243) 1099511627776 := root129_rup_cert (978527493243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P00LogUp = N3.frac (978527493243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978527493243 : Int) * 1099511627776 = (978527493243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P00LogArgument / pow2z q11EdgeS004G029082P00LogK)) = q11EdgeS004G029082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P00LogY_exact : logCoordinate q11EdgeS004G029082P00LogDown = q11EdgeS004G029082P00LogY := by
  have hBridge1 : q11EdgeS004G029082P00LogDown = N3.frac (489263746621) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((489263746621 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-60492067267 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P00LogDown - (1 : Rat)) = N3.frac (-60492067267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((489263746621 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1039019560509 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P00LogDown + (1 : Rat)) = N3.frac (1039019560509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60492067267 : Int) * 549755813888 * (1039019560509 : Int) = (-60492067267 : Int) * 549755813888 * (1039019560509 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P00LogDown - (1 : Rat)) / (q11EdgeS004G029082P00LogDown + (1 : Rat))) = N3.frac (-60492067267) (1039019560509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P00LogDown = ((q11EdgeS004G029082P00LogDown - (1 : Rat)) / (q11EdgeS004G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P00LogDown = N3.frac (-60492067267) (1039019560509) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt23 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60492067267 : Int) * 1039019560509 = (-60492067267 : Int) * 1039019560509 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P00LogDown = q11EdgeS004G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P00LogH0 : Rat := ((26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172 : Rat) / 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685)
def q11EdgeS004G029082P00LogH1 : Rat := ((8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583 : Rat) / 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885)
def q11EdgeS004G029082P00LogH2 : Rat := ((4624521104538369603291608643267565774101689287470989503810883493306599392 : Rat) / 23066610198421126429590891596105050466834291320990677959148921073154588085)
def q11EdgeS004G029082P00LogH3 : Rat := ((612089461901843357750144722344996359073255725195 : Rat) / 4273328949754804992562876799261508358667706390057)
def q11EdgeS004G029082P00LogH4 : Rat := ((441041175190503255976796 : Rat) / 3958392706107823545243297)
def q11EdgeS004G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P00LogP1 : Rat := ((3659290202235252849289 : Rat) / 1079561647120315512339081)
def q11EdgeS004G029082P00LogP2 : Rat := ((13390404784174917696846984635854592947805521 : Rat) / 1165453349933128634335330036162229552363919924561)
def q11EdgeS004G029082P00LogP3 : Rat := ((48999377030695331860838783656377572537635839497273776475095124569 : Rat) / 1258178738095697805250412268878457298190961344781309706862668422172068441)
def q11EdgeS004G029082P00LogP4 : Rat := ((179302940284054524185362845768513932292154973152294645396470827616778599940169638081441 : Rat) / 1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721)
def q11EdgeS004G029082P00LogP5 : Rat := ((656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449 : Rat) / 1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401)
def q11EdgeS004G029082P00LogP6 : Rat := ((2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761 : Rat) / 1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481)
theorem q11EdgeS004G029082P00LogH6_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 6 0 = q11EdgeS004G029082P00LogH6 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P00LogH5_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 5 1 = q11EdgeS004G029082P00LogH5 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1079561647120315512339081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH6)) = q11EdgeS004G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 5 0 q11EdgeS004G029082P00LogH6 q11EdgeS004G029082P00LogH5 q11EdgeS004G029082P00LogH6_exact hBridge32
theorem q11EdgeS004G029082P00LogH4_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 4 2 = q11EdgeS004G029082P00LogH4 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH4 = N3.frac (441041175190503255976796) (3958392706107823545243297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11875178118323470635729891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (1 : Int) * (11875178118323470635729891 : Int) = (3659290202235252849289 : Int) * 1079561647120315512339081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH5) = N3.frac (3659290202235252849289) (11875178118323470635729891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11875178118323470635729891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3958392706107823545243297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11875178118323470635729891 + (3659290202235252849289 : Int) * 9) * (3958392706107823545243297 : Int) = (441041175190503255976796 : Int) * 9 * 11875178118323470635729891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH5)) = N3.frac (441041175190503255976796) (3958392706107823545243297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3958392706107823545243297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3958392706107823545243297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (441041175190503255976796 : Int) * 3958392706107823545243297 = (441041175190503255976796 : Int) * 3958392706107823545243297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH5)) = q11EdgeS004G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 4 1 q11EdgeS004G029082P00LogH5 q11EdgeS004G029082P00LogH4 q11EdgeS004G029082P00LogH5_exact hBridge32
theorem q11EdgeS004G029082P00LogH3_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 3 3 = q11EdgeS004G029082P00LogH3 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH3 = N3.frac (612089461901843357750144722344996359073255725195) (4273328949754804992562876799261508358667706390057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH4 = N3.frac (441041175190503255976796) (3958392706107823545243297) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3958392706107823545243297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (441041175190503255976796 : Int) * (4273328949754804992562876799261508358667706390057 : Int) = (1613897651156930241162322450495164977869098044 : Int) * 1079561647120315512339081 * 3958392706107823545243297 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH4) = N3.frac (1613897651156930241162322450495164977869098044) (4273328949754804992562876799261508358667706390057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4273328949754804992562876799261508358667706390057 + (1613897651156930241162322450495164977869098044 : Int) * 7) * (4273328949754804992562876799261508358667706390057 : Int) = (612089461901843357750144722344996359073255725195 : Int) * 7 * 4273328949754804992562876799261508358667706390057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH4)) = N3.frac (612089461901843357750144722344996359073255725195) (4273328949754804992562876799261508358667706390057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612089461901843357750144722344996359073255725195 : Int) * 4273328949754804992562876799261508358667706390057 = (612089461901843357750144722344996359073255725195 : Int) * 4273328949754804992562876799261508358667706390057 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH4)) = q11EdgeS004G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 3 2 q11EdgeS004G029082P00LogH4 q11EdgeS004G029082P00LogH3 q11EdgeS004G029082P00LogH4_exact hBridge32
theorem q11EdgeS004G029082P00LogH2_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 2 4 = q11EdgeS004G029082P00LogH2 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH2 = N3.frac (4624521104538369603291608643267565774101689287470989503810883493306599392) (23066610198421126429590891596105050466834291320990677959148921073154588085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH3 = N3.frac (612089461901843357750144722344996359073255725195) (4273328949754804992562876799261508358667706390057) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4273328949754804992562876799261508358667706390057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4613322039684225285918178319221010093366858264198135591829784214630917617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (612089461901843357750144722344996359073255725195 : Int) * (4613322039684225285918178319221010093366858264198135591829784214630917617 : Int) = (2239812970828863474686064809311136146966204654570782396219855735136355 : Int) * 1079561647120315512339081 * 4273328949754804992562876799261508358667706390057 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH3) = N3.frac (2239812970828863474686064809311136146966204654570782396219855735136355) (4613322039684225285918178319221010093366858264198135591829784214630917617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4613322039684225285918178319221010093366858264198135591829784214630917617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23066610198421126429590891596105050466834291320990677959148921073154588085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4613322039684225285918178319221010093366858264198135591829784214630917617 + (2239812970828863474686064809311136146966204654570782396219855735136355 : Int) * 5) * (23066610198421126429590891596105050466834291320990677959148921073154588085 : Int) = (4624521104538369603291608643267565774101689287470989503810883493306599392 : Int) * 5 * 4613322039684225285918178319221010093366858264198135591829784214630917617 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH3)) = N3.frac (4624521104538369603291608643267565774101689287470989503810883493306599392) (23066610198421126429590891596105050466834291320990677959148921073154588085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23066610198421126429590891596105050466834291320990677959148921073154588085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23066610198421126429590891596105050466834291320990677959148921073154588085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4624521104538369603291608643267565774101689287470989503810883493306599392 : Int) * 23066610198421126429590891596105050466834291320990677959148921073154588085 = (4624521104538369603291608643267565774101689287470989503810883493306599392 : Int) * 23066610198421126429590891596105050466834291320990677959148921073154588085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH3)) = q11EdgeS004G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 2 3 q11EdgeS004G029082P00LogH3 q11EdgeS004G029082P00LogH2 q11EdgeS004G029082P00LogH3_exact hBridge32
theorem q11EdgeS004G029082P00LogH1_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 1 5 = q11EdgeS004G029082P00LogH1 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH1 = N3.frac (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583) (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH2 = N3.frac (4624521104538369603291608643267565774101689287470989503810883493306599392) (23066610198421126429590891596105050466834291320990677959148921073154588085) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23066610198421126429590891596105050466834291320990677959148921073154588085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (4624521104538369603291608643267565774101689287470989503810883493306599392 : Int) * (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) = (16922464767867405388819375335328456228033851376847592579845726117720094402693552451035275032288 : Int) * 1079561647120315512339081 * 23066610198421126429590891596105050466834291320990677959148921073154588085 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH2) = N3.frac (16922464767867405388819375335328456228033851376847592579845726117720094402693552451035275032288) (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 + (16922464767867405388819375335328456228033851376847592579845726117720094402693552451035275032288 : Int) * 3) * (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) = (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583 : Int) * 3 * 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH2)) = N3.frac (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583) (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583 : Int) * 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 = (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583 : Int) * 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH2)) = q11EdgeS004G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 1 4 q11EdgeS004G029082P00LogH2 q11EdgeS004G029082P00LogH1 q11EdgeS004G029082P00LogH2_exact hBridge32
theorem q11EdgeS004G029082P00LogH0_exact : hsum (q11EdgeS004G029082P00LogY ^ 2) 0 6 = q11EdgeS004G029082P00LogH0 := by
  have hBridge1 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt2 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge6 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge8 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P00LogH0 = N3.frac (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172) (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P00LogH1 = N3.frac (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583) (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885) := rfl
  have hInt19 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3659290202235252849289 : Int) * (8317531697864460429346579754793135493157277811566316047917244410551964159362538559785103742515583 : Int) * (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) = (30436262248776567404098840751460458406770832820400108355156849268621685461870262783354266212658379831183014309232970487 : Int) * 1079561647120315512339081 * 24901827699289779071873281138373421110787731880568405366012196053302732194879535022002205402449885 := rfl
  have hBridge23 : ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH1) = N3.frac (30436262248776567404098840751460458406770832820400108355156849268621685461870262783354266212658379831183014309232970487) (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 + (30436262248776567404098840751460458406770832820400108355156849268621685461870262783354266212658379831183014309232970487 : Int) * 1) * (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) = (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172 : Int) * 1 * 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH1)) = N3.frac (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172) (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172 : Int) * 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 = (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172 : Int) * 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P00LogY ^ 2) * q11EdgeS004G029082P00LogH1)) = q11EdgeS004G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 0 5 q11EdgeS004G029082P00LogH1 q11EdgeS004G029082P00LogH0 q11EdgeS004G029082P00LogH1_exact hBridge32
theorem q11EdgeS004G029082P00LogP0_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P00LogP0 := by
  have hBridge1 : q11EdgeS004G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P00LogP1_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P00LogP1 := by
  have hBridge1 : q11EdgeS004G029082P00LogP1 = N3.frac (3659290202235252849289) (1079561647120315512339081) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3659290202235252849289 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP0 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3659290202235252849289 : Int) * 1079561647120315512339081 = (3659290202235252849289 : Int) * 1079561647120315512339081 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP0 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 0 q11EdgeS004G029082P00LogP0 q11EdgeS004G029082P00LogP1 q11EdgeS004G029082P00LogP0_exact hBridge19
theorem q11EdgeS004G029082P00LogP2_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P00LogP2 := by
  have hBridge1 : q11EdgeS004G029082P00LogP2 = N3.frac (13390404784174917696846984635854592947805521) (1165453349933128634335330036162229552363919924561) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP1 = N3.frac (3659290202235252849289) (1079561647120315512339081) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1165453349933128634335330036162229552363919924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3659290202235252849289 : Int) * (3659290202235252849289 : Int) * (1165453349933128634335330036162229552363919924561 : Int) = (13390404784174917696846984635854592947805521 : Int) * 1079561647120315512339081 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP1 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (13390404784174917696846984635854592947805521) (1165453349933128634335330036162229552363919924561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1165453349933128634335330036162229552363919924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1165453349933128634335330036162229552363919924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13390404784174917696846984635854592947805521 : Int) * 1165453349933128634335330036162229552363919924561 = (13390404784174917696846984635854592947805521 : Int) * 1165453349933128634335330036162229552363919924561 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP1 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 1 q11EdgeS004G029082P00LogP1 q11EdgeS004G029082P00LogP2 q11EdgeS004G029082P00LogP1_exact hBridge19
theorem q11EdgeS004G029082P00LogP3_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P00LogP3 := by
  have hBridge1 : q11EdgeS004G029082P00LogP3 = N3.frac (48999377030695331860838783656377572537635839497273776475095124569) (1258178738095697805250412268878457298190961344781309706862668422172068441) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP2 = N3.frac (13390404784174917696846984635854592947805521) (1165453349933128634335330036162229552363919924561) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1165453349933128634335330036162229552363919924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1258178738095697805250412268878457298190961344781309706862668422172068441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13390404784174917696846984635854592947805521 : Int) * (3659290202235252849289 : Int) * (1258178738095697805250412268878457298190961344781309706862668422172068441 : Int) = (48999377030695331860838783656377572537635839497273776475095124569 : Int) * 1165453349933128634335330036162229552363919924561 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP2 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (48999377030695331860838783656377572537635839497273776475095124569) (1258178738095697805250412268878457298190961344781309706862668422172068441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1258178738095697805250412268878457298190961344781309706862668422172068441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1258178738095697805250412268878457298190961344781309706862668422172068441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48999377030695331860838783656377572537635839497273776475095124569 : Int) * 1258178738095697805250412268878457298190961344781309706862668422172068441 = (48999377030695331860838783656377572537635839497273776475095124569 : Int) * 1258178738095697805250412268878457298190961344781309706862668422172068441 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP2 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 2 q11EdgeS004G029082P00LogP2 q11EdgeS004G029082P00LogP3 q11EdgeS004G029082P00LogP2_exact hBridge19
theorem q11EdgeS004G029082P00LogP4_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P00LogP4 := by
  have hBridge1 : q11EdgeS004G029082P00LogP4 = N3.frac (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441) (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP3 = N3.frac (48999377030695331860838783656377572537635839497273776475095124569) (1258178738095697805250412268878457298190961344781309706862668422172068441) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1258178738095697805250412268878457298190961344781309706862668422172068441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48999377030695331860838783656377572537635839497273776475095124569 : Int) * (3659290202235252849289 : Int) * (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 : Int) = (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441 : Int) * 1258178738095697805250412268878457298190961344781309706862668422172068441 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP3 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441) (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441 : Int) * 1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 = (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441 : Int) * 1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP3 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 3 q11EdgeS004G029082P00LogP3 q11EdgeS004G029082P00LogP4 q11EdgeS004G029082P00LogP3_exact hBridge19
theorem q11EdgeS004G029082P00LogP5_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P00LogP5 := by
  have hBridge1 : q11EdgeS004G029082P00LogP5 = N3.frac (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449) (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP4 = N3.frac (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441) (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179302940284054524185362845768513932292154973152294645396470827616778599940169638081441 : Int) * (3659290202235252849289 : Int) * (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 : Int) = (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449 : Int) * 1358281510870351585738542607547641151497512648031003929055210693816512665175247364836483931042721 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP4 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449) (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449 : Int) * 1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 = (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449 : Int) * 1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP4 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 4 q11EdgeS004G029082P00LogP4 q11EdgeS004G029082P00LogP5 q11EdgeS004G029082P00LogP4_exact hBridge19
theorem q11EdgeS004G029082P00LogP6_exact : (q11EdgeS004G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P00LogP6 := by
  have hBridge1 : q11EdgeS004G029082P00LogP6 = N3.frac (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761) (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481) := rfl
  have hBridge2 : q11EdgeS004G029082P00LogP5 = N3.frac (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449) (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401) := rfl
  have hBridge3 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hInt4 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge8 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge10 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge9.trans hBridge8
  have hInt11 : (1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656121492613413344772989539163597963592534454216787933932398718334886590826155657868708281625748914680945449 : Int) * (3659290202235252849289 : Int) * (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 : Int) = (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761 : Int) * 1466348625128267497250030138429380450480351546156236418979568526353857322775328441450325865732754722280784478810048879401 * 1079561647120315512339081 := rfl
  have hBridge15 : (q11EdgeS004G029082P00LogP5 * (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761) (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761 : Int) * 1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 = (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761 : Int) * 1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 := rfl
  have hBridge19 : (q11EdgeS004G029082P00LogP5 * (q11EdgeS004G029082P00LogY ^ 2)) = q11EdgeS004G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00LogY ^ 2) 5 q11EdgeS004G029082P00LogP5 q11EdgeS004G029082P00LogP6 q11EdgeS004G029082P00LogP5_exact hBridge19
def q11EdgeS004G029082P00LogPositive : QI := ⟨((349018487125 : Rat) / 274877906944), ((698036974251 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P00LogPositive_exact : logPos q11EdgeS004G029082P00LogArgument q11EdgeS004G029082P00LogK = q11EdgeS004G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P00LogArgument q11EdgeS004G029082P00LogK q11EdgeS004G029082P00LogDown q11EdgeS004G029082P00LogUp q11EdgeS004G029082P00LogY q11EdgeS004G029082P00LogH0 q11EdgeS004G029082P00LogP6 q11EdgeS004G029082P00LogPositive
    q11EdgeS004G029082P00LogDown_exact q11EdgeS004G029082P00LogUp_exact q11EdgeS004G029082P00LogY_exact q11EdgeS004G029082P00LogH0_exact q11EdgeS004G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00LogDown = N3.frac (489263746621) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P00LogUp = N3.frac (978527493243) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P00LogY = N3.frac (-60492067267) (1039019560509) := rfl
  have hBridge7 : q11EdgeS004G029082P00LogH0 = N3.frac (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172) (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685) := rfl
  have hBridge8 : q11EdgeS004G029082P00LogP6 = N3.frac (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761) (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (489263746621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489263746620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1039019560509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039019560508 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60492067267 : Int) * 1 < (0 : Int) * 1039019560509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60492067266 rfl
  have hBridge16 : q11EdgeS004G029082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P00LogY) = N3.frac (60492067267) (1039019560509) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60492067267) (1039019560509))
  have hInt18 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60492067267 : Int) * (26913494389600347350321318045290102050546549179018067789647246499089339269676225022705995137979828288312231792493462426172 : Int) * (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) = (-1628052913005731317162202385259789805770956487051884581739707241424242565343838857384159660250850719305692995490410514741733645311924 : Int) * 1039019560509 * 26883058127351570782917219204538641592139778346197667681292089649820717584214354759922640871767169908481048778184229455685 := rfl
  have hBridge22 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0) = N3.frac (-1628052913005731317162202385259789805770956487051884581739707241424242565343838857384159660250850719305692995490410514741733645311924) (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1628052913005731317162202385259789805770956487051884581739707241424242565343838857384159660250850719305692995490410514741733645311924 : Int) * (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) = (-3256105826011462634324404770519579611541912974103769163479414482848485130687677714768319320501701438611385990980821029483467290623848 : Int) * 1 * 27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) = N3.frac (-3256105826011462634324404770519579611541912974103769163479414482848485130687677714768319320501701438611385990980821029483467290623848) (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1644782237293379385928976033648320489699336065534353139889016634056873114851505836704208374125833744105719172657820882647490579662961579666408648339187134829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60492067267 : Int) * (2400938949396233276920905591247590807216141523506931487514051842715280541390028320348361024329201510730526114949382477233627435761 : Int) * (1644782237293379385928976033648320489699336065534353139889016634056873114851505836704208374125833744105719172657820882647490579662961579666408648339187134829 : Int) = (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 1039019560509 * 1583013736996082531687825034804173991665769510418530002540072357024709222149705095667312057562392672190368872856371564712022796976547752388170481 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) = N3.frac (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187) (1644782237293379385928976033648320489699336065534353139889016634056873114851505836704208374125833744105719172657820882647490579662961579666408648339187134829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1039019560509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60492067267 : Int) * (-60492067267 : Int) * (1079561647120315512339081 : Int) = (3659290202235252849289 : Int) * 1039019560509 * 1039019560509 := rfl
  have hBridge37 : (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) = N3.frac (3659290202235252849289) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P00LogY ^ 2) = (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogY) := pow_two q11EdgeS004G029082P00LogY
  have hBridge39 : (q11EdgeS004G029082P00LogY ^ 2) = N3.frac (3659290202235252849289) (1079561647120315512339081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1079561647120315512339081 - (3659290202235252849289 : Int) * 1) * (1079561647120315512339081 : Int) = (1075902356918080259489792 : Int) * 1 * 1079561647120315512339081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2)) = N3.frac (1075902356918080259489792) (1079561647120315512339081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1644782237293379385928976033648320489699336065534353139889016634056873114851505836704208374125833744105719172657820882647490579662961579666408648339187134829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1079561647120315512339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1639207071167579195358311250629710705500814925667739767969313392536277392068463597098744353122995111973577782561205015771213453065644738407127313756693987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1075902356918080259489792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 1079561647120315512339081 * (1639207071167579195358311250629710705500814925667739767969313392536277392068463597098744353122995111973577782561205015771213453065644738407127313756693987328 : Int) = (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 1644782237293379385928976033648320489699336065534353139889016634056873114851505836704208374125833744105719172657820882647490579662961579666408648339187134829 * (1075902356918080259489792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))) = N3.frac (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187) (1639207071167579195358311250629710705500814925667739767969313392536277392068463597098744353122995111973577782561205015771213453065644738407127313756693987328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1639207071167579195358311250629710705500814925667739767969313392536277392068463597098744353122995111973577782561205015771213453065644738407127313756693987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * (819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 : Int) = (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 1 * 1639207071167579195358311250629710705500814925667739767969313392536277392068463597098744353122995111973577782561205015771213453065644738407127313756693987328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2)))) = N3.frac (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187) (819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G029082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((978527493243 : Int) * 549755813888 - (489263746621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (978527493242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (489263746621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (978527493242 : Int) = (1 : Int) * 1099511627776 * (489263746621 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) / q11EdgeS004G029082P00LogDown) = N3.frac (1) (978527493242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3256105826011462634324404770519579611541912974103769163479414482848485130687677714768319320501701438611385990980821029483467290623848 : Int) * 819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 - (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665) * (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) = (-5254877898870645807496454742933133080556250092736411431308367437763121948579664276808966096848754239909333049944238620602342654661713240601718097851135074709 : Int) * 27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 * 819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) = N3.frac (-5254877898870645807496454742933133080556250092736411431308367437763121948579664276808966096848754239909333049944238620602342654661713240601718097851135074709) (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5254877898870645807496454742933133080556250092736411431308367437763121948579664276808966096848754239909333049944238620602342654661713240601718097851135074709 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) * (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Int) = (5458523644112079310121977856518544625539949148702439534560855798513607625573454950431184904764885659526399087898105789962855569459696154936849697606670028928181121217234043 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogK : Rat) * L2.lo)) = N3.frac (5458523644112079310121977856518544625539949148702439534560855798513607625573454950431184904764885659526399087898105789962855569459696154936849697606670028928181121217234043) (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3256105826011462634324404770519579611541912974103769163479414482848485130687677714768319320501701438611385990980821029483467290623848 : Int) * 819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 + (145237760430837252423923259664305669561809662048173161283460394677258054438541770837548079956923081339509008055818219112927686918471133335187 : Int) * 27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665) * (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) = (-5254877898870629831342807350835366448997687019112759632245542138715380767936249778422977857253962109620537788405291274611456514657610818556157066026468204139 : Int) * 27932023240618729626997454142828153965172940526162975525456940069214949694993407078703834525422165504484709053264369516080640991543665 * 819603535583789597679155625314855352750407462833869883984656696268138696034231798549372176561497555986788891280602507885606726532822369203563656878346993664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) = N3.frac (-5254877898870629831342807350835366448997687019112759632245542138715380767936249778422977857253962109620537788405291274611456514657610818556157066026468204139) (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (978527493242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5254877898870629831342807350835366448997687019112759632245542138715380767936249778422977857253962109620537788405291274611456514657610818556157066026468204139 : Int) * 978527493242 + (1 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) * (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) = (-5254877898824562454832252707935006636817703671569026959268637302012192554283701867254613623651921328555647977934150986592571808437978550079716597393771945579 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 * 978527493242 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) / q11EdgeS004G029082P00LogDown)) = N3.frac (-5254877898824562454832252707935006636817703671569026959268637302012192554283701867254613623651921328555647977934150986592571808437978550079716597393771945579) (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5254877898824562454832252707935006636817703671569026959268637302012192554283701867254613623651921328555647977934150986592571808437978550079716597393771945579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520) * (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Int) = (5458523644116474161115549941318534640520575592560778707004462647865743768450487673490252414393238626711812068114308751423762325313787891386035854869088164546619079196113797 : Int) * 45078194457108427872353559392317044401272410455862843619156118294747628281882748920215469710882365579273389020433137933708369959305230306196001128309084651520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) / q11EdgeS004G029082P00LogDown)) + ((q11EdgeS004G029082P00LogK : Rat) * L2.hi)) = N3.frac (5458523644116474161115549941318534640520575592560778707004462647865743768450487673490252414393238626711812068114308751423762325313787891386035854869088164546619079196113797) (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1396073948500 : Int) * 4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 ≤ (5458523644112079310121977856518544625539949148702439534560855798513607625573454950431184904764885659526399087898105789962855569459696154936849697606670028928181121217234043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2985105904216674161542370626884870159715879588585254242316698829872700165964435996678775019605465431031607856244766602225965458767712476720835071465433188513773123291578368 rfl
  have hInt115 : (5458523644112079310121977856518544625539949148702439534560855798513607625573454950431184904764885659526399087898105789962855569459696154936849697606670028928181121217234043 : Int) * 1099511627776 < ((1396073948500 : Int)+1) * 4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313885724154414617177870861792826488049509897333061990284096753351370219194364979141334320192733801000537550519563110995429076230726387624334103521318811486226876708421631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogK : Rat) * L2.lo))) = N3.frac (1396073948500) 1099511627776 := root129_rdn_cert (1396073948500 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1396073948502 : Int)-1) * 4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 < (5458523644116474161115549941318534640520575592560778707004462647865743768450487673490252414393238626711812068114308751423762325313787891386035854869088164546619079196113797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3518304045620999254053057898102379902823271548041868505465924724136986916298762729003589431720205279316065015353819007092393217044335694423354180250524804337338472802025471 rfl
  have hInt119 : (5458523644116474161115549941318534640520575592560778707004462647865743768450487673490252414393238626711812068114308751423762325313787891386035854869088164546619079196113797 : Int) * 1099511627776 ≤ (1396073948502 : Int) * 4298991628371088778720241488677696647765389485918316232600795583224070385158800975820109339798199232032145406764329713221394534998438864345169174986752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780687582750089524667183590575316744942117937876447727134870859087083468860038246816519908077993952716080391410510706129001317954103169921814994736227195662661527197974528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) / q11EdgeS004G029082P00LogDown)) + ((q11EdgeS004G029082P00LogK : Rat) * L2.hi))) = N3.frac (1396073948502) 1099511627776 := root129_rup_cert (1396073948502 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P00LogPositive.lo = N3.frac (349018487125) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G029082P00LogPositive.hi = N3.frac (698036974251) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1396073948500 : Int) * 274877906944 = (349018487125 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogK : Rat) * L2.lo))) = q11EdgeS004G029082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1396073948502 : Int) * 549755813888 = (698036974251 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P00LogY * q11EdgeS004G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P00LogY) * q11EdgeS004G029082P00LogP6) / ((1 : Rat) - (q11EdgeS004G029082P00LogY ^ 2))))) + ((q11EdgeS004G029082P00LogUp - q11EdgeS004G029082P00LogDown) / q11EdgeS004G029082P00LogDown)) + ((q11EdgeS004G029082P00LogK : Rat) * L2.hi))) = q11EdgeS004G029082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P00LogValue : QI := ⟨((349018487125 : Rat) / 274877906944), ((698036974251 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P00LogValue_exact : logI q11EdgeS004G029082P00LogArgument = q11EdgeS004G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P00LogArgument q11EdgeS004G029082P00LogK q11EdgeS004G029082P00LogPositive q11EdgeS004G029082P00LogValue q11EdgeS004G029082P00LogK_exact q11EdgeS004G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00LogArgument = N3.frac (539469180281525283586356812602145433740241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (539469180281525283586356812602145433740241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539469180281525283586356812602145433740240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P00LogPositive.lo = N3.frac (349018487125) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G029082P00LogPositive.hi = N3.frac (698036974251) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G029082P00LogValue.lo = N3.frac (349018487125) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G029082P00LogValue.hi = N3.frac (698036974251) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (349018487125 : Int) * 274877906944 = (349018487125 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G029082P00LogPositive.lo = q11EdgeS004G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (698036974251 : Int) * 549755813888 = (698036974251 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G029082P00LogPositive.hi = q11EdgeS004G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P00AtanMagnitude : Rat := ((214381994473477498557 : Rat) / 118242887637500000000)
def q11EdgeS004G029082P00AtanReduced : Rat := ((118242887637500000000 : Rat) / 214381994473477498557)
def q11EdgeS004G029082P00AtanRatio : Rat := ((22103780801522501443 : Rat) / 547006876584454997114)
def q11EdgeS004G029082P00AtanDown : Rat := ((22214861503 : Rat) / 549755813888)
def q11EdgeS004G029082P00AtanUp : Rat := ((44429723007 : Rat) / 1099511627776)
def q11EdgeS004G029082P00AtanIndex : Nat := 2
theorem q11EdgeS004G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P00AtanArgument = q11EdgeS004G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P00AtanArgument = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (0 : Int) * 118242887637500000000 ≤ (214381994473477498557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214381994473477498557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P00AtanMagnitude = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214381994473477498557 : Int) * 118242887637500000000 = (214381994473477498557 : Int) * 118242887637500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P00AtanArgument = q11EdgeS004G029082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P00AtanMagnitude = q11EdgeS004G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P00AtanMagnitude = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (1 : Int) * 118242887637500000000 < (214381994473477498557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96139106835977498556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 118242887637500000000 * (214381994473477498557 : Int) = (118242887637500000000 : Int) * 1 * (214381994473477498557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P00AtanMagnitude) = N3.frac (118242887637500000000) (214381994473477498557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P00AtanReduced = N3.frac (118242887637500000000) (214381994473477498557) := rfl
  have hInt14 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118242887637500000000 : Int) * 214381994473477498557 = (118242887637500000000 : Int) * 214381994473477498557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P00AtanMagnitude) = q11EdgeS004G029082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P00AtanIndex_exact : atIdx q11EdgeS004G029082P00AtanReduced = q11EdgeS004G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P00AtanReduced = N3.frac (118242887637500000000) (214381994473477498557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (214381994473477498557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214381994473477498556 rfl
  have hInt12 : (1 : Int) * 214381994473477498557 ≤ (118242887637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731561106626522501443 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (214381994473477498557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214381994473477498556 rfl
  have hInt24 : (3 : Int) * 214381994473477498557 ≤ (118242887637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302797117679567504329 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (214381994473477498557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214381994473477498556 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (118242887637500000000 : Int) * 8 < (5 : Int) * 214381994473477498557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125966871267387492784 rfl
  have hBridge37 : q11EdgeS004G029082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G029082P00AtanIndex]
theorem q11EdgeS004G029082P00AtanRatio_exact : (q11EdgeS004G029082P00AtanReduced - (q11EdgeS004G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P00AtanReduced * ((q11EdgeS004G029082P00AtanIndex : Rat) / 4)) = q11EdgeS004G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P00AtanReduced = N3.frac (118242887637500000000) (214381994473477498557) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G029082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428763988946954997114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((118242887637500000000 : Int) * 2 - (1 : Int) * 214381994473477498557) * (428763988946954997114 : Int) = (22103780801522501443 : Int) * 214381994473477498557 * 2 := rfl
  have hBridge16 : (q11EdgeS004G029082P00AtanReduced - ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (22103780801522501443) (428763988946954997114) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118242887637500000000 : Int) * (1 : Int) * (214381994473477498557 : Int) = (59121443818750000000 : Int) * 214381994473477498557 * 2 := rfl
  have hBridge22 : (q11EdgeS004G029082P00AtanReduced * ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (59121443818750000000) (214381994473477498557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 214381994473477498557 + (59121443818750000000 : Int) * 1) * (214381994473477498557 : Int) = (273503438292227498557 : Int) * 1 * 214381994473477498557 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P00AtanReduced * ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (273503438292227498557) (214381994473477498557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (428763988946954997114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (214381994473477498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547006876584454997114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273503438292227498557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22103780801522501443 : Int) * 214381994473477498557 * (547006876584454997114 : Int) = (22103780801522501443 : Int) * 428763988946954997114 * (273503438292227498557 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P00AtanReduced - ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P00AtanReduced * ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22103780801522501443) (547006876584454997114) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P00AtanRatio = N3.frac (22103780801522501443) (547006876584454997114) := rfl
  have hInt35 : (547006876584454997114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (547006876584454997114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22103780801522501443 : Int) * 547006876584454997114 = (22103780801522501443 : Int) * 547006876584454997114 := rfl
  have hBridge38 : ((q11EdgeS004G029082P00AtanReduced - ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P00AtanReduced * ((q11EdgeS004G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P00AtanDown_exact : rdn q11EdgeS004G029082P00AtanRatio = q11EdgeS004G029082P00AtanDown := by
  have hBridge1 : q11EdgeS004G029082P00AtanRatio = N3.frac (22103780801522501443) (547006876584454997114) := rfl
  have hInt2 : 0 < (547006876584454997114 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44429723006 : Int) * 547006876584454997114 ≤ (22103780801522501443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61340653436689476084 rfl
  have hInt4 : (22103780801522501443 : Int) * 1099511627776 < ((44429723006 : Int)+1) * 547006876584454997114 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485666223147765521029 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P00AtanRatio) = N3.frac (44429723006) 1099511627776 := root129_rdn_cert (44429723006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44429723006 : Int) * 549755813888 = (22214861503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P00AtanRatio) = q11EdgeS004G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P00AtanUp_exact : rup q11EdgeS004G029082P00AtanRatio = q11EdgeS004G029082P00AtanUp := by
  have hBridge1 : q11EdgeS004G029082P00AtanRatio = N3.frac (22103780801522501443) (547006876584454997114) := rfl
  have hInt2 : 0 < (547006876584454997114 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44429723007 : Int)-1) * 547006876584454997114 < (22103780801522501443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61340653436689476083 rfl
  have hInt4 : (22103780801522501443 : Int) * 1099511627776 ≤ (44429723007 : Int) * 547006876584454997114 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485666223147765521030 rfl
  have hBridge5 : (rup q11EdgeS004G029082P00AtanRatio) = N3.frac (44429723007) 1099511627776 := root129_rup_cert (44429723007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P00AtanUp = N3.frac (44429723007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44429723007 : Int) * 1099511627776 = (44429723007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P00AtanRatio) = q11EdgeS004G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P00AtanH0 : Rat := ((8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G029082P00AtanH1 : Rat := ((9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G029082P00AtanH2 : Rat := ((19109355465967013544693654079793286691945842419284017713520018264595053637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G029082P00AtanH3 : Rat := ((9031572078314348671259455422332840886939909843775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G029082P00AtanH4 : Rat := ((3320104503295852987670903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P00AtanP1 : Rat := ((493500071597471419009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G029082P00AtanP2 : Rat := ((243542320666709416759796595810628046542081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G029082P00AtanP3 : Rat := ((120188152686035440424811992156241682524291841598741830701817729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G029082P00AtanP4 : Rat := ((59312861955726316691556937739833416144527378747842170674859165869020239901303810561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G029082P00AtanP5 : Rat := ((29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G029082P00AtanP6 : Rat := ((14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G029082P00AtanH6_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 6 0 = q11EdgeS004G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P00AtanH5_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 5 1 = q11EdgeS004G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-493500071597471419009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH6)) = q11EdgeS004G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 5 0 q11EdgeS004G029082P00AtanH6 q11EdgeS004G029082P00AtanH5 q11EdgeS004G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9cc4076f87d8fb6e : q11EdgeS004G029082P00AtanH4 = N3.frac (3320104503295852987670903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanH4_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 4 2 = q11EdgeS004G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH4 = N3.frac (3320104503295852987670903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9cc4076f87d8fb6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-493500071597471419009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-493500071597471419009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH5) = N3.frac (-493500071597471419009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-493500071597471419009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320104503295852987670903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH5)) = N3.frac (3320104503295852987670903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320104503295852987670903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320104503295852987670903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH5)) = q11EdgeS004G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 4 1 q11EdgeS004G029082P00AtanH5 q11EdgeS004G029082P00AtanH4 q11EdgeS004G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_306f9091b8e35e98 : q11EdgeS004G029082P00AtanH3 = N3.frac (9031572078314348671259455422332840886939909843775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanH3_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 3 3 = q11EdgeS004G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH3 = N3.frac (9031572078314348671259455422332840886939909843775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_306f9091b8e35e98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH4 = N3.frac (3320104503295852987670903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9cc4076f87d8fb6e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-493500071597471419009 : Int) * (3320104503295852987670903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1638471810087590732263497157022899597310395127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH4) = N3.frac (-1638471810087590732263497157022899597310395127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1638471810087590732263497157022899597310395127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031572078314348671259455422332840886939909843775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH4)) = N3.frac (9031572078314348671259455422332840886939909843775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031572078314348671259455422332840886939909843775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031572078314348671259455422332840886939909843775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH4)) = q11EdgeS004G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 3 2 q11EdgeS004G029082P00AtanH4 q11EdgeS004G029082P00AtanH3 q11EdgeS004G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd6b9d4ba267762e : q11EdgeS004G029082P00AtanH2 = N3.frac (19109355465967013544693654079793286691945842419284017713520018264595053637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanH2_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 2 4 = q11EdgeS004G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH2 = N3.frac (19109355465967013544693654079793286691945842419284017713520018264595053637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd6b9d4ba267762e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH3 = N3.frac (9031572078314348671259455422332840886939909843775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_306f9091b8e35e98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-493500071597471419009 : Int) * (9031572078314348671259455422332840886939909843775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4457081467285854815097834087725572449726330314458763478099776755318975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH3) = N3.frac (-4457081467285854815097834087725572449726330314458763478099776755318975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4457081467285854815097834087725572449726330314458763478099776755318975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19109355465967013544693654079793286691945842419284017713520018264595053637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH3)) = N3.frac (19109355465967013544693654079793286691945842419284017713520018264595053637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19109355465967013544693654079793286691945842419284017713520018264595053637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19109355465967013544693654079793286691945842419284017713520018264595053637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH3)) = q11EdgeS004G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 2 3 q11EdgeS004G029082P00AtanH3 q11EdgeS004G029082P00AtanH2 q11EdgeS004G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5456160d3c4c5abc : q11EdgeS004G029082P00AtanH1 = N3.frac (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanH1_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 1 5 = q11EdgeS004G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH1 = N3.frac (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5456160d3c4c5abc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH2 = N3.frac (19109355465967013544693654079793286691945842419284017713520018264595053637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd6b9d4ba267762e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-493500071597471419009 : Int) * (19109355465967013544693654079793286691945842419284017713520018264595053637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9430468290636252994562981950561467193050105475300312432414914282590452712983512548260856385733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH2) = N3.frac (-9430468290636252994562981950561467193050105475300312432414914282590452712983512548260856385733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9430468290636252994562981950561467193050105475300312432414914282590452712983512548260856385733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH2)) = N3.frac (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH2)) = q11EdgeS004G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 1 4 q11EdgeS004G029082P00AtanH2 q11EdgeS004G029082P00AtanH1 q11EdgeS004G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2af5a96b3c497e74 : q11EdgeS004G029082P00AtanH0 = N3.frac (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanH0_exact : hsum (-q11EdgeS004G029082P00AtanDown ^ 2) 0 6 = q11EdgeS004G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge8 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (-493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P00AtanH0 = N3.frac (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2af5a96b3c497e74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P00AtanH1 = N3.frac (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5456160d3c4c5abc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-493500071597471419009 : Int) * (9627542291430657282811101356431597487362120688751004176977089214759064950711390844000650121785147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4751192810128713415074179826473898618581939402028154654803068982349120462294170964170602090732207274026937442309659323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH1) = N3.frac (-4751192810128713415074179826473898618581939402028154654803068982349120462294170964170602090732207274026937442309659323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4751192810128713415074179826473898618581939402028154654803068982349120462294170964170602090732207274026937442309659323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH1)) = N3.frac (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P00AtanDown ^ 2)) * q11EdgeS004G029082P00AtanH1)) = q11EdgeS004G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P00AtanDown ^ 2) 0 5 q11EdgeS004G029082P00AtanH1 q11EdgeS004G029082P00AtanH0 q11EdgeS004G029082P00AtanH1_exact hBridge33
theorem q11EdgeS004G029082P00AtanP0_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e02f3d97edf79856 : q11EdgeS004G029082P00AtanP1 = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP1_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP1 = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e02f3d97edf79856
  have hBridge2 : q11EdgeS004G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP0 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (493500071597471419009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (493500071597471419009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP0 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 0 q11EdgeS004G029082P00AtanP0 q11EdgeS004G029082P00AtanP1 q11EdgeS004G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_421f7e74acf6eaf4 : q11EdgeS004G029082P00AtanP2 = N3.frac (243542320666709416759796595810628046542081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP2_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP2 = N3.frac (243542320666709416759796595810628046542081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_421f7e74acf6eaf4
  have hBridge2 : q11EdgeS004G029082P00AtanP1 = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e02f3d97edf79856
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (493500071597471419009 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (243542320666709416759796595810628046542081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP1 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (243542320666709416759796595810628046542081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243542320666709416759796595810628046542081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (243542320666709416759796595810628046542081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP1 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 1 q11EdgeS004G029082P00AtanP1 q11EdgeS004G029082P00AtanP2 q11EdgeS004G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5e6693ca17c54fa : q11EdgeS004G029082P00AtanP3 = N3.frac (120188152686035440424811992156241682524291841598741830701817729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP3_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP3 = N3.frac (120188152686035440424811992156241682524291841598741830701817729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5e6693ca17c54fa
  have hBridge2 : q11EdgeS004G029082P00AtanP2 = N3.frac (243542320666709416759796595810628046542081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_421f7e74acf6eaf4
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243542320666709416759796595810628046542081 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (120188152686035440424811992156241682524291841598741830701817729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP2 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (120188152686035440424811992156241682524291841598741830701817729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120188152686035440424811992156241682524291841598741830701817729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (120188152686035440424811992156241682524291841598741830701817729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP2 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 2 q11EdgeS004G029082P00AtanP2 q11EdgeS004G029082P00AtanP3 q11EdgeS004G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6ca26c6d294b2f2 : q11EdgeS004G029082P00AtanP4 = N3.frac (59312861955726316691556937739833416144527378747842170674859165869020239901303810561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP4_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP4 = N3.frac (59312861955726316691556937739833416144527378747842170674859165869020239901303810561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6ca26c6d294b2f2
  have hBridge2 : q11EdgeS004G029082P00AtanP3 = N3.frac (120188152686035440424811992156241682524291841598741830701817729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5e6693ca17c54fa
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120188152686035440424811992156241682524291841598741830701817729 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (59312861955726316691556937739833416144527378747842170674859165869020239901303810561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP3 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (59312861955726316691556937739833416144527378747842170674859165869020239901303810561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59312861955726316691556937739833416144527378747842170674859165869020239901303810561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (59312861955726316691556937739833416144527378747842170674859165869020239901303810561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP3 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 3 q11EdgeS004G029082P00AtanP3 q11EdgeS004G029082P00AtanP4 q11EdgeS004G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_394e498bc0f81cc6 : q11EdgeS004G029082P00AtanP5 = N3.frac (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP5_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP5 = N3.frac (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_394e498bc0f81cc6
  have hBridge2 : q11EdgeS004G029082P00AtanP4 = N3.frac (59312861955726316691556937739833416144527378747842170674859165869020239901303810561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6ca26c6d294b2f2
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59312861955726316691556937739833416144527378747842170674859165869020239901303810561 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP4 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP4 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 4 q11EdgeS004G029082P00AtanP4 q11EdgeS004G029082P00AtanP5 q11EdgeS004G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8fe78fab8e4fb9bd : q11EdgeS004G029082P00AtanP6 = N3.frac (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanP6_exact : (q11EdgeS004G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P00AtanP6 = N3.frac (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe78fab8e4fb9bd
  have hBridge2 : q11EdgeS004G029082P00AtanP5 = N3.frac (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_394e498bc0f81cc6
  have hBridge3 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22214861503 : Int) * (22214861503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (493500071597471419009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P00AtanDown ^ 2) = (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanDown) := pow_two q11EdgeS004G029082P00AtanDown
  have hBridge10 : (q11EdgeS004G029082P00AtanDown ^ 2) = N3.frac (493500071597471419009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29270901621801875942024567242099816156433744080650785134961567581241138084724086870797639636099590354049 : Int) * (493500071597471419009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P00AtanP5 * (q11EdgeS004G029082P00AtanDown ^ 2)) = N3.frac (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P00AtanP5 * (q11EdgeS004G029082P00AtanDown ^ 2)) = q11EdgeS004G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P00AtanDown ^ 2) 5 q11EdgeS004G029082P00AtanP5 q11EdgeS004G029082P00AtanP6 q11EdgeS004G029082P00AtanP5_exact hBridge19
def q11EdgeS004G029082P00AtanSeries : QI := ⟨((762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097 : Rat) / (45045 * 2 ^ 507)), ((762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G029082P00AtanShifted : QI := ⟨((907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G029082P00AtanPositive : QI := ⟨((384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Rat) / (859165191650390625 * 2 ^ 507)), ((1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G029082P00AtanValue : QI := ⟨((146614665581 : Rat) / 137438953472), ((586458662325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8d582dd17502ed8b : q11EdgeS004G029082P00AtanSeries.lo = N3.frac (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a31c4921403d1de : q11EdgeS004G029082P00AtanSeries.hi = N3.frac (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanSeries_exact : atser q11EdgeS004G029082P00AtanRatio = q11EdgeS004G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P00AtanRatio q11EdgeS004G029082P00AtanDown q11EdgeS004G029082P00AtanUp q11EdgeS004G029082P00AtanH0 q11EdgeS004G029082P00AtanP6 q11EdgeS004G029082P00AtanSeries
    q11EdgeS004G029082P00AtanDown_exact q11EdgeS004G029082P00AtanUp_exact q11EdgeS004G029082P00AtanH0_exact q11EdgeS004G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00AtanDown = N3.frac (22214861503) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P00AtanUp = N3.frac (44429723007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P00AtanH0 = N3.frac (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2af5a96b3c497e74
  have hBridge7 : q11EdgeS004G029082P00AtanP6 = N3.frac (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe78fab8e4fb9bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22214861503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22214861503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22214861503 : Int) * (8733037701302310996699925752781373898795901041216389298429410476343182139584927254223057082592546685231250885688129856837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (194003223034908321525522740648421238199810080094715582918340689153901049129182372858895284959056656792473973953007889620713172646011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) = N3.frac (194003223034908321525522740648421238199810080094715582918340689153901049129182372858895284959056656792473973953007889620713172646011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22214861503 : Int) * (14445192046081768052973122088260130268763514614399485591066456918389251272375335547035015635984814199862341268356264738717441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) = N3.frac (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat)) = N3.frac (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((194003223034908321525522740648421238199810080094715582918340689153901049129182372858895284959056656792473973953007889620713172646011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) - ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat))) = N3.frac (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((194003223034908321525522740648421238199810080094715582918340689153901049129182372858895284959056656792473973953007889620713172646011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (320897940687943671110167874572208936157319644218401021919985434510933390859684609010535614644842110461129672941855777633010433665573823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (762240392599907810538847225846943951661584497293897379728422589173804216060615774959826126478281545001666592723804612292186478351053399266095515028209554487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) + ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat))) = N3.frac (762240392599907810538847225846943951661584497293897379728422589173804216060615774959826126478281545001666592723804612292186478351053399266095515028209554487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44429723007 : Int) * 549755813888 - (22214861503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G029082P00AtanUp - q11EdgeS004G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((762240392599907810538847225846943951661584497293897379728422589173804216060615774959826126478281545001666592723804612292186478351053399266095515028209554487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) + ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P00AtanUp - q11EdgeS004G029082P00AtanDown)) = N3.frac (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P00AtanSeries.lo = N3.frac (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d582dd17502ed8b
  have hBridge52 : q11EdgeS004G029082P00AtanSeries.hi = N3.frac (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a31c4921403d1de
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) - ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat))) = q11EdgeS004G029082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanH0) + ((q11EdgeS004G029082P00AtanDown * q11EdgeS004G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P00AtanUp - q11EdgeS004G029082P00AtanDown)) = q11EdgeS004G029082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad3d2b19e034031e : q11EdgeS004G029082P00AtanShifted.lo = N3.frac (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9228003cf3563b0c : q11EdgeS004G029082P00AtanShifted.hi = N3.frac (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanShifted_exact : atanS q11EdgeS004G029082P00AtanReduced = q11EdgeS004G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P00AtanReduced q11EdgeS004G029082P00AtanRatio q11EdgeS004G029082P00AtanIndex q11EdgeS004G029082P00AtanSeries q11EdgeS004G029082P00AtanShifted
    q11EdgeS004G029082P00AtanIndex_exact q11EdgeS004G029082P00AtanRatio_exact q11EdgeS004G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P00AtanSeries.lo = N3.frac (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d582dd17502ed8b
  have hBridge9 : q11EdgeS004G029082P00AtanSeries.hi = N3.frac (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a31c4921403d1de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (762240392599907808315024496879494310868121126508489452158197454740285134155116713799057727820667204558654783235048786796557844863992860269333209725782961097 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G029082P00AtanSeries.lo) = N3.frac (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (762240392617073235764553264672942980862760422128180290291941098144806501857286291314212887020068555305926235770788792481684007810077502545450195303065736247 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G029082P00AtanSeries.hi) = N3.frac (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P00AtanShifted.lo = N3.frac (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad3d2b19e034031e
  have hBridge21 : q11EdgeS004G029082P00AtanShifted.hi = N3.frac (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9228003cf3563b0c
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G029082P00AtanSeries.lo) = q11EdgeS004G029082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G029082P00AtanSeries.hi) = q11EdgeS004G029082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a055fa6d6f807967 : q11EdgeS004G029082P00AtanPositive.lo = N3.frac (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e6ac74c438b25f2 : q11EdgeS004G029082P00AtanPositive.hi = N3.frac (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P00AtanPositive_exact : atanP q11EdgeS004G029082P00AtanMagnitude = q11EdgeS004G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P00AtanMagnitude q11EdgeS004G029082P00AtanReduced q11EdgeS004G029082P00AtanShifted q11EdgeS004G029082P00AtanPositive
    q11EdgeS004G029082P00AtanReduced_exact q11EdgeS004G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00AtanMagnitude = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (1 : Int) * 118242887637500000000 < (214381994473477498557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96139106835977498556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082P00AtanShifted.lo = N3.frac (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad3d2b19e034031e
  have hBridge24 : q11EdgeS004G029082P00AtanShifted.hi = N3.frac (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9228003cf3563b0c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (181444793324132574318819183270278456673645040750470340792016600617853921860376370438824808206905648901220507749867060567145577356135132815078238327726644005740850836617243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P00AtanShifted.hi) = N3.frac (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (907223966619025848863420948354334184675990540337771212300763290503065592717220295992792986003957301903102354127212632582140120194947975950625882298501004594262577138100089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P00AtanShifted.lo) = N3.frac (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P00AtanPositive.lo = N3.frac (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a055fa6d6f807967
  have hBridge46 : q11EdgeS004G029082P00AtanPositive.hi = N3.frac (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e6ac74c438b25f2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P00AtanShifted.hi) = q11EdgeS004G029082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P00AtanShifted.lo) = q11EdgeS004G029082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P00AtanValue_exact : atanI q11EdgeS004G029082P00AtanArgument = q11EdgeS004G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P00AtanArgument q11EdgeS004G029082P00AtanMagnitude q11EdgeS004G029082P00AtanPositive q11EdgeS004G029082P00AtanValue
    q11EdgeS004G029082P00AtanMagnitude_exact q11EdgeS004G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00AtanArgument = N3.frac (214381994473477498557) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (0 : Int) * 118242887637500000000 ≤ (214381994473477498557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214381994473477498557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P00AtanPositive.lo = N3.frac (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a055fa6d6f807967
  have hBridge10 : q11EdgeS004G029082P00AtanPositive.hi = N3.frac (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e6ac74c438b25f2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1172917324648 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 350969737626182616894732624812440124146455232001195847327708046322681124628230274852049099507566912020527611604388079598241755256615046318316527822564793553964986875772928 rfl
  have hInt13 : (384018414157813151510598996120966622841233690058414584937665585091926770380461072251814985438111132140934688197346149745604159349424732795446756105345009904012198961530853 : Int) * 1099511627776 < ((1172917324648 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9015320803216090465482536060604807034205512539843833927845810307910542508118761585248022828420277332162062923263149402271407148437218159435385080910406446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P00AtanPositive.lo) = N3.frac (1172917324648) 1099511627776 := root129_rdn_cert (1172917324648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1172917324650 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1754848933189859996513309859603078674593726592914644075860990093608530469042631052872967769700840516872857369984138190834571351800813278130083269032724016577758799956279295 rfl
  have hInt17 : (1920092070790702780292669575062626180582408492728479539627164156659363860518355763876170773899535329218606053667253098715425805196042632827011918926983571566446469675227271 : Int) * 1099511627776 ≤ (1172917324650 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45076358957133540287765944762145981309577129790554330416779189544427866639114129313517841979095429890591002654117954167994460224448044258676295484651983422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G029082P00AtanPositive.hi) = N3.frac (1172917324650) 1099511627776 := root129_rup_cert (1172917324650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P00AtanValue.lo = N3.frac (146614665581) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G029082P00AtanValue.hi = N3.frac (586458662325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172917324648 : Int) * 137438953472 = (146614665581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P00AtanPositive.lo) = q11EdgeS004G029082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1172917324650 : Int) * 549755813888 = (586458662325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P00AtanPositive.hi) = q11EdgeS004G029082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P00 : EV := ⟨⟨((405515055449 : Rat) / 1099511627776), ((405515055453 : Rat) / 1099511627776)⟩, ⟨((349018487125 : Rat) / 549755813888), ((698036974251 : Rat) / 1099511627776)⟩, ⟨((146614665581 : Rat) / 137438953472), ((586458662325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G029082P00AtU_exact : edge q11EdgeS004G029082P00U q11EdgeS004G029082Y = q11EdgeS004G029082P00 := by
  refine q11Edge082_exact q11EdgeS004G029082P00U q11EdgeS004G029082Y q11EdgeS004G029082P00LogArgument q11EdgeS004G029082P00AtanArgument q11EdgeS004G029082P00LogValue q11EdgeS004G029082P00AtanValue q11EdgeS004G029082P00
    q11EdgeS004G029082P00LogArgument_exact q11EdgeS004G029082P00AtanArgument_exact q11EdgeS004G029082P00LogValue_exact q11EdgeS004G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P00U = N3.frac (643145983420432495671) (389284149374231645000) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (643145983420432495671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643145983420432495671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P00LogValue.lo = N3.frac (349018487125) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G029082P00LogValue.hi = N3.frac (698036974251) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (349018487125 : Int) * (549755813888 : Int) = (349018487125 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) = N3.frac (349018487125) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (698036974251 : Int) * (1099511627776 : Int) = (698036974251 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) = N3.frac (698036974251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P00AtanValue.lo = N3.frac (146614665581) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G029082P00AtanValue.hi = N3.frac (586458662325) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((349018487125 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-200737326763 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-200737326763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (643145983420432495671 : Int) * (-200737326763 : Int) * (214011224372928483891620085760000 : Int) = (-129103405430178338294293109942973 : Int) * 389284149374231645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (-129103405430178338294293109942973) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (146614665581 : Int) * (334392538082700756080656384 : Int) = (325052651780696656029140625 : Int) * 77856829874846329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.lo) = N3.frac (325052651780696656029140625) (334392538082700756080656384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129103405430178338294293109942973 : Int) * 334392538082700756080656384 + (325052651780696656029140625 : Int) * 214011224372928483891620085760000) * (214011224372928483891620085760000 : Int) = (78930291709467521564356890057027 : Int) * 214011224372928483891620085760000 * 334392538082700756080656384 := rfl
  have hBridge57 : ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.lo)) = N3.frac (78930291709467521564356890057027) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((698036974251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-401474653525 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-401474653525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17120897949834278711329606860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (643145983420432495671 : Int) * (-401474653525 : Int) * (17120897949834278711329606860800 : Int) = (-10328272434388541224206631495611 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10328272434388541224206631495611) (17120897949834278711329606860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (586458662325 : Int) * (1337570152330803024322625536 : Int) = (1300210607125003678259765625 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.hi) = N3.frac (1300210607125003678259765625) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17120897949834278711329606860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17120897949834278711329606860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10328272434388541224206631495611 : Int) * 1337570152330803024322625536 + (1300210607125003678259765625 : Int) * 17120897949834278711329606860800) * (17120897949834278711329606860800 : Int) = (6314423336811505857518368504389 : Int) * 17120897949834278711329606860800 * 1337570152330803024322625536 := rfl
  have hBridge77 : ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.hi)) = N3.frac (6314423336811505857518368504389) (17120897949834278711329606860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214011224372928483891620085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (405515055449 : Int) * 214011224372928483891620085760000 ≤ (78930291709467521564356890057027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14677905608603745794290930941952 rfl
  have hInt80 : (78930291709467521564356890057027 : Int) * 1099511627776 < ((405515055449 : Int)+1) * 214011224372928483891620085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199333318764324738097329154818047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.lo))) = N3.frac (405515055449) 1099511627776 := root129_rdn_cert (405515055449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17120897949834278711329606860800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((405515055453 : Int)-1) * 17120897949834278711329606860800 < (6314423336811505857518368504389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9299661250531455273888345227263 rfl
  have hInt84 : (6314423336811505857518368504389 : Int) * 1099511627776 ≤ (405515055453 : Int) * 17120897949834278711329606860800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7821236699302823437441261633536 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.hi))) = N3.frac (405515055453) 1099511627776 := root129_rup_cert (405515055453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P00.g.lo = N3.frac (405515055449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (405515055449 : Int) * 1099511627776 = (405515055449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.lo))) = q11EdgeS004G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P00.g.hi = N3.frac (405515055453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405515055453 : Int) * 1099511627776 = (405515055453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P00AtanValue.hi))) = q11EdgeS004G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P00.l.lo = N3.frac (349018487125) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (349018487125 : Int) * 549755813888 = (349018487125 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.lo) = q11EdgeS004G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P00.l.hi = N3.frac (698036974251) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (698036974251 : Int) * 1099511627776 = (698036974251 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P00LogValue.hi) = q11EdgeS004G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P00.a.lo = N3.frac (146614665581) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (146614665581 : Int) * 137438953472 = (146614665581 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G029082P00AtanValue.lo = q11EdgeS004G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P00.a.hi = N3.frac (586458662325) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (586458662325 : Int) * 549755813888 = (586458662325 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G029082P00AtanValue.hi = q11EdgeS004G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P00_exact : edge (q11EdgeS004G029082X - pinnedEdge 0) q11EdgeS004G029082Y = q11EdgeS004G029082P00 := by
  rw [q11EdgeS004G029082P00U_exact]
  exact q11EdgeS004G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
