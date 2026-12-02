/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082F00U : Rat := ((14743150776594217319541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082F00LogArgument : Rat := ((233188050389397177613182662450474490900450681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082F00AtanArgument : Rat := ((4914383592198072439847 : Rat) / 1326128683550000000000)
theorem q11EdgeS004G014082F00U_exact : q11EdgeS004G014082X + frequencyEdge 0 = q11EdgeS004G014082F00U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 2 + (1 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (14743150776594217319541 : Int) * 5603632866192731045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G014082X + frequencyEdge 0) = N3.frac (14743150776594217319541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082F00U = N3.frac (14743150776594217319541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14743150776594217319541 : Int) * 5603632866192731045000 = (14743150776594217319541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X + frequencyEdge 0) = q11EdgeS004G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082F00LogArgument_exact : q11EdgeS004G014082F00U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082F00LogArgument := by
  have hBridge1 : q11EdgeS004G014082F00U = N3.frac (14743150776594217319541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14743150776594217319541 : Int) * (14743150776594217319541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (217360494821390673247760162450474490900450681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082F00U * q11EdgeS004G014082F00U) = N3.frac (217360494821390673247760162450474490900450681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00U ^ 2) = (q11EdgeS004G014082F00U * q11EdgeS004G014082F00U) := pow_two q11EdgeS004G014082F00U
  have hBridge8 : (q11EdgeS004G014082F00U ^ 2) = N3.frac (217360494821390673247760162450474490900450681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((217360494821390673247760162450474490900450681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082F00U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082F00LogArgument = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 = (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082F00U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082F00AtanArgument_exact : q11EdgeS004G014082F00U / q11EdgeS004G014082Y = q11EdgeS004G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G014082F00U = N3.frac (14743150776594217319541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14743150776594217319541 : Int) * 1120726573238546209 * (1326128683550000000000 : Int) = (4914383592198072439847 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082F00U / q11EdgeS004G014082Y) = N3.frac (4914383592198072439847) (1326128683550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082F00AtanArgument = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hInt10 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4914383592198072439847 : Int) * 1326128683550000000000 = (4914383592198072439847 : Int) * 1326128683550000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082F00U / q11EdgeS004G014082Y) = q11EdgeS004G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082F00LogK : Int := 3
def q11EdgeS004G014082F00LogDown : Rat := ((510324933549 : Rat) / 549755813888)
def q11EdgeS004G014082F00LogUp : Rat := ((1020649867099 : Rat) / 1099511627776)
def q11EdgeS004G014082F00LogY : Rat := ((-39430880339 : Rat) / 1060080747437)
theorem q11EdgeS004G014082F00LogK_exact : logRed q11EdgeS004G014082F00LogArgument = q11EdgeS004G014082F00LogK := by
  have hBridge1 : q11EdgeS004G014082F00LogArgument = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (683017524139487146660643888318644493539721 : Int) * 233188050389397177613182662450474490900450681 + (-5072228270282931767937074916014136225849275 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082F00LogArgument.num = (233188050389397177613182662450474490900450681 : Int) ∧ q11EdgeS004G014082F00LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (683017524139487146660643888318644493539721) (-5072228270282931767937074916014136225849275) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 233188050389397177613182662450474490900450681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (233188050389397177613182662450474490900450681 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 233188050389397177613182662450474490900450681 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251205610392602895937265561565654336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233188050389397177613182662450474490900450681 : Int) * 1 * (251205610392602895937265561565654336200000000 : Int) = (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082F00LogArgument / pow2z (3 : Int)) = N3.frac (233188050389397177613182662450474490900450681) (251205610392602895937265561565654336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (251205610392602895937265561565654336200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251205610392602895937265561565654336199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (233188050389397177613182662450474490900450681 : Int) * 3 ≤ (4 : Int) * 251205610392602895937265561565654336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305258290402220050909514258911193872098647957 rfl
  have hBridge42 : (q11EdgeS004G014082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (251205610392602895937265561565654336200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251205610392602895937265561565654336199999999 rfl
  have hInt45 : (2 : Int) * 251205610392602895937265561565654336200000000 ≤ (233188050389397177613182662450474490900450681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197152930382985740965016864220114800301352043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 233188050389397177613182662450474490900450681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G014082F00LogDown_exact : rdn (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK) = q11EdgeS004G014082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogArgument = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251205610392602895937265561565654336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233188050389397177613182662450474490900450681 : Int) * 1 * (251205610392602895937265561565654336200000000 : Int) = (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK) = N3.frac (233188050389397177613182662450474490900450681) (251205610392602895937265561565654336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251205610392602895937265561565654336200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1020649867098 : Int) * 251205610392602895937265561565654336200000000 ≤ (233188050389397177613182662450474490900450681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75888068190636109425325429582017890717715456 rfl
  have hInt18 : (233188050389397177613182662450474490900450681 : Int) * 1099511627776 < ((1020649867098 : Int)+1) * 251205610392602895937265561565654336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175317542201966786511940131983636445482284543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK)) = N3.frac (1020649867098) 1099511627776 := root129_rdn_cert (1020649867098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F00LogDown = N3.frac (510324933549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020649867098 : Int) * 549755813888 = (510324933549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK)) = q11EdgeS004G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F00LogUp_exact : rup (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK) = q11EdgeS004G014082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogArgument = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251205610392602895937265561565654336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233188050389397177613182662450474490900450681 : Int) * 1 * (251205610392602895937265561565654336200000000 : Int) = (233188050389397177613182662450474490900450681 : Int) * 31400701299075361992158195195706792025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK) = N3.frac (233188050389397177613182662450474490900450681) (251205610392602895937265561565654336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251205610392602895937265561565654336200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1020649867099 : Int)-1) * 251205610392602895937265561565654336200000000 < (233188050389397177613182662450474490900450681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75888068190636109425325429582017890717715455 rfl
  have hInt18 : (233188050389397177613182662450474490900450681 : Int) * 1099511627776 ≤ (1020649867099 : Int) * 251205610392602895937265561565654336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175317542201966786511940131983636445482284544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK)) = N3.frac (1020649867099) 1099511627776 := root129_rup_cert (1020649867099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F00LogUp = N3.frac (1020649867099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020649867099 : Int) * 1099511627776 = (1020649867099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082F00LogArgument / pow2z q11EdgeS004G014082F00LogK)) = q11EdgeS004G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F00LogY_exact : logCoordinate q11EdgeS004G014082F00LogDown = q11EdgeS004G014082F00LogY := by
  have hBridge1 : q11EdgeS004G014082F00LogDown = N3.frac (510324933549) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((510324933549 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-39430880339 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082F00LogDown - (1 : Rat)) = N3.frac (-39430880339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((510324933549 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1060080747437 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082F00LogDown + (1 : Rat)) = N3.frac (1060080747437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39430880339 : Int) * 549755813888 * (1060080747437 : Int) = (-39430880339 : Int) * 549755813888 * (1060080747437 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082F00LogDown - (1 : Rat)) / (q11EdgeS004G014082F00LogDown + (1 : Rat))) = N3.frac (-39430880339) (1060080747437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082F00LogDown = ((q11EdgeS004G014082F00LogDown - (1 : Rat)) / (q11EdgeS004G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082F00LogDown = N3.frac (-39430880339) (1060080747437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt23 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39430880339 : Int) * 1060080747437 = (-39430880339 : Int) * 1060080747437 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082F00LogDown = q11EdgeS004G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082F00LogH0 : Rat := ((6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332 : Rat) / 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785)
def q11EdgeS004G014082F00LogH1 : Rat := ((1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107 : Rat) / 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265)
def q11EdgeS004G014082F00LogH2 : Rat := ((984456111433455627499492795230177545424899695601225228265133523736249097312 : Rat) / 4917415683600592470772667658002342830608042952774260975840027816550023829185)
def q11EdgeS004G014082F00LogH3 : Rat := ((125157996543349116886764537939207454880982670972895 : Rat) / 875163151111905802380319925362588697821270197011973)
def q11EdgeS004G014082F00LogH4 : Rat := ((12375476250871251233552948 : Rat) / 111253347917572269624827931)
def q11EdgeS004G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F00LogP1 : Rat := ((1554794324308536754921 : Rat) / 1123771191086588582068969)
def q11EdgeS004G014082F00LogP2 : Rat := ((2417385390902039366688294665945181217716241 : Rat) / 1262861689916169989004790657088872579828672722961)
def q11EdgeS004G014082F00LogP3 : Rat := ((3758537085440864291253863527050044275202779691607532192738371961 : Rat) / 1419167585454716441781433667533143674057155253325905043532475560331897209)
def q11EdgeS004G014082F00LogP4 : Rat := ((5843752128146605673287947437997042957873795978174300604204363862632086169603595170081 : Rat) / 1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521)
def q11EdgeS004G014082F00LogP5 : Rat := ((9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601 : Rat) / 1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849)
def q11EdgeS004G014082F00LogP6 : Rat := ((14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521 : Rat) / 2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681)
theorem q11EdgeS004G014082F00LogH6_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 6 0 = q11EdgeS004G014082F00LogH6 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082F00LogH5_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 5 1 = q11EdgeS004G014082F00LogH5 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1123771191086588582068969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH6)) = q11EdgeS004G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 5 0 q11EdgeS004G014082F00LogH6 q11EdgeS004G014082F00LogH5 q11EdgeS004G014082F00LogH6_exact hBridge32
theorem q11EdgeS004G014082F00LogH4_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 4 2 = q11EdgeS004G014082F00LogH4 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH4 = N3.frac (12375476250871251233552948) (111253347917572269624827931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12361483101952474402758659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (1 : Int) * (12361483101952474402758659 : Int) = (1554794324308536754921 : Int) * 1123771191086588582068969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH5) = N3.frac (1554794324308536754921) (12361483101952474402758659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12361483101952474402758659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111253347917572269624827931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12361483101952474402758659 + (1554794324308536754921 : Int) * 9) * (111253347917572269624827931 : Int) = (12375476250871251233552948 : Int) * 9 * 12361483101952474402758659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH5)) = N3.frac (12375476250871251233552948) (111253347917572269624827931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111253347917572269624827931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111253347917572269624827931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12375476250871251233552948 : Int) * 111253347917572269624827931 = (12375476250871251233552948 : Int) * 111253347917572269624827931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH5)) = q11EdgeS004G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 4 1 q11EdgeS004G014082F00LogH5 q11EdgeS004G014082F00LogH4 q11EdgeS004G014082F00LogH5_exact hBridge32
theorem q11EdgeS004G014082F00LogH3_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 3 3 = q11EdgeS004G014082F00LogH3 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH3 = N3.frac (125157996543349116886764537939207454880982670972895) (875163151111905802380319925362588697821270197011973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH4 = N3.frac (12375476250871251233552948) (111253347917572269624827931) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111253347917572269624827931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125023307301700828911474275051798385403038599573139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (12375476250871251233552948 : Int) * (125023307301700828911474275051798385403038599573139 : Int) = (19241320235469710755751841058438496849153057108 : Int) * 1123771191086588582068969 * 111253347917572269624827931 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH4) = N3.frac (19241320235469710755751841058438496849153057108) (125023307301700828911474275051798385403038599573139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125023307301700828911474275051798385403038599573139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (875163151111905802380319925362588697821270197011973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125023307301700828911474275051798385403038599573139 + (19241320235469710755751841058438496849153057108 : Int) * 7) * (875163151111905802380319925362588697821270197011973 : Int) = (125157996543349116886764537939207454880982670972895 : Int) * 7 * 125023307301700828911474275051798385403038599573139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH4)) = N3.frac (125157996543349116886764537939207454880982670972895) (875163151111905802380319925362588697821270197011973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (875163151111905802380319925362588697821270197011973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (875163151111905802380319925362588697821270197011973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125157996543349116886764537939207454880982670972895 : Int) * 875163151111905802380319925362588697821270197011973 = (125157996543349116886764537939207454880982670972895 : Int) * 875163151111905802380319925362588697821270197011973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH4)) = q11EdgeS004G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 3 2 q11EdgeS004G014082F00LogH4 q11EdgeS004G014082F00LogH3 q11EdgeS004G014082F00LogH4_exact hBridge32
theorem q11EdgeS004G014082F00LogH2_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 2 4 = q11EdgeS004G014082F00LogH2 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH2 = N3.frac (984456111433455627499492795230177545424899695601225228265133523736249097312) (4917415683600592470772667658002342830608042952774260975840027816550023829185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH3 = N3.frac (125157996543349116886764537939207454880982670972895) (875163151111905802380319925362588697821270197011973) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (875163151111905802380319925362588697821270197011973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (983483136720118494154533531600468566121608590554852195168005563310004765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (125157996543349116886764537939207454880982670972895 : Int) * (983483136720118494154533531600468566121608590554852195168005563310004765837 : Int) = (194594942667426668991852725941795860658221009274606619425592085248866295 : Int) * 1123771191086588582068969 * 875163151111905802380319925362588697821270197011973 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH3) = N3.frac (194594942667426668991852725941795860658221009274606619425592085248866295) (983483136720118494154533531600468566121608590554852195168005563310004765837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (983483136720118494154533531600468566121608590554852195168005563310004765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4917415683600592470772667658002342830608042952774260975840027816550023829185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 983483136720118494154533531600468566121608590554852195168005563310004765837 + (194594942667426668991852725941795860658221009274606619425592085248866295 : Int) * 5) * (4917415683600592470772667658002342830608042952774260975840027816550023829185 : Int) = (984456111433455627499492795230177545424899695601225228265133523736249097312 : Int) * 5 * 983483136720118494154533531600468566121608590554852195168005563310004765837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH3)) = N3.frac (984456111433455627499492795230177545424899695601225228265133523736249097312) (4917415683600592470772667658002342830608042952774260975840027816550023829185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4917415683600592470772667658002342830608042952774260975840027816550023829185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4917415683600592470772667658002342830608042952774260975840027816550023829185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (984456111433455627499492795230177545424899695601225228265133523736249097312 : Int) * 4917415683600592470772667658002342830608042952774260975840027816550023829185 = (984456111433455627499492795230177545424899695601225228265133523736249097312 : Int) * 4917415683600592470772667658002342830608042952774260975840027816550023829185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH3)) = q11EdgeS004G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 2 3 q11EdgeS004G014082F00LogH3 q11EdgeS004G014082F00LogH2 q11EdgeS004G014082F00LogH3_exact hBridge32
theorem q11EdgeS004G014082F00LogH1_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 1 5 = q11EdgeS004G014082F00LogH1 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH1 = N3.frac (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107) (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH2 = N3.frac (984456111433455627499492795230177545424899695601225228265133523736249097312) (4917415683600592470772667658002342830608042952774260975840027816550023829185) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4917415683600592470772667658002342830608042952774260975840027816550023829185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (984456111433455627499492795230177545424899695601225228265133523736249097312 : Int) * (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) = (1530626774587589207325894475844713597752624742106192374544956699807801153573173481069160023872352 : Int) * 1123771191086588582068969 * 4917415683600592470772667658002342830608042952774260975840027816550023829185 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH2) = N3.frac (1530626774587589207325894475844713597752624742106192374544956699807801153573173481069160023872352) (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 + (1530626774587589207325894475844713597752624742106192374544956699807801153573173481069160023872352 : Int) * 3) * (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) = (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107 : Int) * 3 * 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH2)) = N3.frac (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107) (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107 : Int) * 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 = (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107 : Int) * 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH2)) = q11EdgeS004G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 1 4 q11EdgeS004G014082F00LogH2 q11EdgeS004G014082F00LogH1 q11EdgeS004G014082F00LogH2_exact hBridge32
theorem q11EdgeS004G014082F00LogH0_exact : hsum (q11EdgeS004G014082F00LogY ^ 2) 0 6 = q11EdgeS004G014082F00LogH0 := by
  have hBridge1 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt2 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge6 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge8 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F00LogH0 = N3.frac (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332) (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F00LogH1 = N3.frac (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107) (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265) := rfl
  have hInt19 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1554794324308536754921 : Int) * (1843547320050490596098165435464779541105457830509862269282742497794261821926887034564395146405559107 : Int) * (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) = (2866336909808716279900488732267782400241800447299437370370089318175255228998522247161876275088359542889242572268438615547 : Int) * 1123771191086588582068969 * 5526050079827709020672518622966804482523115617303268230724592623283362062319941583249977959145060265 := rfl
  have hBridge23 : ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH1) = N3.frac (2866336909808716279900488732267782400241800447299437370370089318175255228998522247161876275088359542889242572268438615547) (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 + (2866336909808716279900488732267782400241800447299437370370089318175255228998522247161876275088359542889242572268438615547 : Int) * 1) * (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) = (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332 : Int) * 1 * 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH1)) = N3.frac (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332) (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332 : Int) * 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 = (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332 : Int) * 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F00LogY ^ 2) * q11EdgeS004G014082F00LogH1)) = q11EdgeS004G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 0 5 q11EdgeS004G014082F00LogH1 q11EdgeS004G014082F00LogH0 q11EdgeS004G014082F00LogH1_exact hBridge32
theorem q11EdgeS004G014082F00LogP0_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F00LogP0 := by
  have hBridge1 : q11EdgeS004G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082F00LogP1_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F00LogP1 := by
  have hBridge1 : q11EdgeS004G014082F00LogP1 = N3.frac (1554794324308536754921) (1123771191086588582068969) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1554794324308536754921 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP0 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1554794324308536754921 : Int) * 1123771191086588582068969 = (1554794324308536754921 : Int) * 1123771191086588582068969 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP0 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 0 q11EdgeS004G014082F00LogP0 q11EdgeS004G014082F00LogP1 q11EdgeS004G014082F00LogP0_exact hBridge19
theorem q11EdgeS004G014082F00LogP2_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F00LogP2 := by
  have hBridge1 : q11EdgeS004G014082F00LogP2 = N3.frac (2417385390902039366688294665945181217716241) (1262861689916169989004790657088872579828672722961) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP1 = N3.frac (1554794324308536754921) (1123771191086588582068969) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1262861689916169989004790657088872579828672722961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1554794324308536754921 : Int) * (1554794324308536754921 : Int) * (1262861689916169989004790657088872579828672722961 : Int) = (2417385390902039366688294665945181217716241 : Int) * 1123771191086588582068969 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP1 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (2417385390902039366688294665945181217716241) (1262861689916169989004790657088872579828672722961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1262861689916169989004790657088872579828672722961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1262861689916169989004790657088872579828672722961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2417385390902039366688294665945181217716241 : Int) * 1262861689916169989004790657088872579828672722961 = (2417385390902039366688294665945181217716241 : Int) * 1262861689916169989004790657088872579828672722961 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP1 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 1 q11EdgeS004G014082F00LogP1 q11EdgeS004G014082F00LogP2 q11EdgeS004G014082F00LogP1_exact hBridge19
theorem q11EdgeS004G014082F00LogP3_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F00LogP3 := by
  have hBridge1 : q11EdgeS004G014082F00LogP3 = N3.frac (3758537085440864291253863527050044275202779691607532192738371961) (1419167585454716441781433667533143674057155253325905043532475560331897209) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP2 = N3.frac (2417385390902039366688294665945181217716241) (1262861689916169989004790657088872579828672722961) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1262861689916169989004790657088872579828672722961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1419167585454716441781433667533143674057155253325905043532475560331897209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2417385390902039366688294665945181217716241 : Int) * (1554794324308536754921 : Int) * (1419167585454716441781433667533143674057155253325905043532475560331897209 : Int) = (3758537085440864291253863527050044275202779691607532192738371961 : Int) * 1262861689916169989004790657088872579828672722961 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP2 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (3758537085440864291253863527050044275202779691607532192738371961) (1419167585454716441781433667533143674057155253325905043532475560331897209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1419167585454716441781433667533143674057155253325905043532475560331897209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1419167585454716441781433667533143674057155253325905043532475560331897209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3758537085440864291253863527050044275202779691607532192738371961 : Int) * 1419167585454716441781433667533143674057155253325905043532475560331897209 = (3758537085440864291253863527050044275202779691607532192738371961 : Int) * 1419167585454716441781433667533143674057155253325905043532475560331897209 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP2 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 2 q11EdgeS004G014082F00LogP2 q11EdgeS004G014082F00LogP3 q11EdgeS004G014082F00LogP2_exact hBridge19
theorem q11EdgeS004G014082F00LogP4_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F00LogP4 := by
  have hBridge1 : q11EdgeS004G014082F00LogP4 = N3.frac (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081) (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP3 = N3.frac (3758537085440864291253863527050044275202779691607532192738371961) (1419167585454716441781433667533143674057155253325905043532475560331897209) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1419167585454716441781433667533143674057155253325905043532475560331897209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3758537085440864291253863527050044275202779691607532192738371961 : Int) * (1554794324308536754921 : Int) * (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 : Int) = (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081 : Int) * 1419167585454716441781433667533143674057155253325905043532475560331897209 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP3 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081) (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081 : Int) * 1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 = (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081 : Int) * 1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP3 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 3 q11EdgeS004G014082F00LogP3 q11EdgeS004G014082F00LogP4 q11EdgeS004G014082F00LogP3_exact hBridge19
theorem q11EdgeS004G014082F00LogP5_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F00LogP5 := by
  have hBridge1 : q11EdgeS004G014082F00LogP5 = N3.frac (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601) (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP4 = N3.frac (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081) (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5843752128146605673287947437997042957873795978174300604204363862632086169603595170081 : Int) * (1554794324308536754921 : Int) * (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 : Int) = (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601 : Int) * 1594819647857924681290770165358385132041303208456931668318785749865328156513691654617598256607521 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP4 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601) (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601 : Int) * 1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 = (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601 : Int) * 1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP4 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 4 q11EdgeS004G014082F00LogP4 q11EdgeS004G014082F00LogP5 q11EdgeS004G014082F00LogP4_exact hBridge19
theorem q11EdgeS004G014082F00LogP6_exact : (q11EdgeS004G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F00LogP6 := by
  have hBridge1 : q11EdgeS004G014082F00LogP6 = N3.frac (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521) (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681) := rfl
  have hBridge2 : q11EdgeS004G014082F00LogP5 = N3.frac (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601) (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849) := rfl
  have hBridge3 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hInt4 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge8 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge10 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge9.trans hBridge8
  have hInt11 : (1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9085832641508275458875340554785415954626772581415646779052635120191067312062195980937691502955780808718601 : Int) * (1554794324308536754921 : Int) * (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 : Int) = (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521 : Int) * 1792212375241593789846174357940942327320978785687709047536311592014672014326149468936035483972521878740149508085186115849 * 1123771191086588582068969 := rfl
  have hBridge15 : (q11EdgeS004G014082F00LogP5 * (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521) (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521 : Int) * 2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 = (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521 : Int) * 2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 := rfl
  have hBridge19 : (q11EdgeS004G014082F00LogP5 * (q11EdgeS004G014082F00LogY ^ 2)) = q11EdgeS004G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00LogY ^ 2) 5 q11EdgeS004G014082F00LogP5 q11EdgeS004G014082F00LogP6 q11EdgeS004G014082F00LogP5_exact hBridge19
def q11EdgeS004G014082F00LogPositive : QI := ⟨((2204537289031 : Rat) / 1099511627776), ((2204537289033 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082F00LogPositive_exact : logPos q11EdgeS004G014082F00LogArgument q11EdgeS004G014082F00LogK = q11EdgeS004G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082F00LogArgument q11EdgeS004G014082F00LogK q11EdgeS004G014082F00LogDown q11EdgeS004G014082F00LogUp q11EdgeS004G014082F00LogY q11EdgeS004G014082F00LogH0 q11EdgeS004G014082F00LogP6 q11EdgeS004G014082F00LogPositive
    q11EdgeS004G014082F00LogDown_exact q11EdgeS004G014082F00LogUp_exact q11EdgeS004G014082F00LogY_exact q11EdgeS004G014082F00LogH0_exact q11EdgeS004G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00LogDown = N3.frac (510324933549) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082F00LogUp = N3.frac (1020649867099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082F00LogY = N3.frac (-39430880339) (1060080747437) := rfl
  have hBridge7 : q11EdgeS004G014082F00LogH0 = N3.frac (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332) (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785) := rfl
  have hBridge8 : q11EdgeS004G014082F00LogP6 = N3.frac (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521) (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (510324933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510324933548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1060080747437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060080747436 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39430880339 : Int) * 1 < (0 : Int) * 1060080747437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39430880338 rfl
  have hBridge16 : q11EdgeS004G014082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082F00LogY) = N3.frac (39430880339) (1060080747437) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39430880339) (1060080747437))
  have hInt18 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39430880339 : Int) * (6212882217121931198096894638997632946567433292855211287083689755649013784869106432110524828239876669377507288087438330032332 : Int) * (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) = (-244979415263635886044749557037806267620344442964938579913559147033596411834535224502405331724815104938342355494676180960546873093120548 : Int) * 1060080747437 * 6210015880212122481816994150265365164167191492407911849713319666330838529640107909863362951964788309834618045515169891416785 := rfl
  have hBridge22 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0) = N3.frac (-244979415263635886044749557037806267620344442964938579913559147033596411834535224502405331724815104938342355494676180960546873093120548) (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-244979415263635886044749557037806267620344442964938579913559147033596411834535224502405331724815104938342355494676180960546873093120548 : Int) * (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) = (-489958830527271772089499114075612535240688885929877159827118294067192823669070449004810663449630209876684710989352361921093746186241096 : Int) * 1 * 6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) = N3.frac (-489958830527271772089499114075612535240688885929877159827118294067192823669070449004810663449630209876684710989352361921093746186241096) (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2135041462038041324512204795991837471282403297480688423769781729052151614835479883365816139966175349028177880564437758085439810800693890906171304419221197597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39430880339 : Int) * (14126601022634306801454135755195755527274987604161599284837361111619395170933867760092682934938320935402782438500530176790985521 : Int) * (2135041462038041324512204795991837471282403297480688423769781729052151614835479883365816139966175349028177880564437758085439810800693890906171304419221197597 : Int) = (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 1060080747437 * 2014036635605369894292267674007776784706575604437342813689137700630269478575910898255510980833346886927289219957140084692217878559579837341989681 := rfl
  have hBridge32 : ((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) = N3.frac (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619) (2135041462038041324512204795991837471282403297480688423769781729052151614835479883365816139966175349028177880564437758085439810800693890906171304419221197597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1060080747437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39430880339 : Int) * (-39430880339 : Int) * (1123771191086588582068969 : Int) = (1554794324308536754921 : Int) * 1060080747437 * 1060080747437 := rfl
  have hBridge37 : (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) = N3.frac (1554794324308536754921) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082F00LogY ^ 2) = (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogY) := pow_two q11EdgeS004G014082F00LogY
  have hBridge39 : (q11EdgeS004G014082F00LogY ^ 2) = N3.frac (1554794324308536754921) (1123771191086588582068969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1123771191086588582068969 - (1554794324308536754921 : Int) * 1) * (1123771191086588582068969 : Int) = (1122216396762280045314048 : Int) * 1 * 1123771191086588582068969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2)) = N3.frac (1122216396762280045314048) (1123771191086588582068969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2135041462038041324512204795991837471282403297480688423769781729052151614835479883365816139966175349028177880564437758085439810800693890906171304419221197597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1123771191086588582068969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2132087524106841618583130399096694853149726185688045671372784729464426500315818133727426765780462873704359675195046914395932314873427768867996088793902874624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1122216396762280045314048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 1123771191086588582068969 * (2132087524106841618583130399096694853149726185688045671372784729464426500315818133727426765780462873704359675195046914395932314873427768867996088793902874624 : Int) = (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 2135041462038041324512204795991837471282403297480688423769781729052151614835479883365816139966175349028177880564437758085439810800693890906171304419221197597 * (1122216396762280045314048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))) = N3.frac (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619) (2132087524106841618583130399096694853149726185688045671372784729464426500315818133727426765780462873704359675195046914395932314873427768867996088793902874624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2132087524106841618583130399096694853149726185688045671372784729464426500315818133727426765780462873704359675195046914395932314873427768867996088793902874624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * (1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 : Int) = (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 1 * 2132087524106841618583130399096694853149726185688045671372784729464426500315818133727426765780462873704359675195046914395932314873427768867996088793902874624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2)))) = N3.frac (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619) (1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G014082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G014082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1020649867099 : Int) * 549755813888 - (510324933549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1020649867098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (510324933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1020649867098 : Int) = (1 : Int) * 1099511627776 * (510324933549 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) / q11EdgeS004G014082F00LogDown) = N3.frac (1) (1020649867098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-489958830527271772089499114075612535240688885929877159827118294067192823669070449004810663449630209876684710989352361921093746186241096 : Int) * 1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 - (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045) * (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) = (-91639972226029258530556045972294505423961387619307983324229487200643206078982834114064879198960607359661456053685184041660749765042942845560315155430614172713 : Int) * 6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 * 1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) = N3.frac (-91639972226029258530556045972294505423961387619307983324229487200643206078982834114064879198960607359661456053685184041660749765042942845560315155430614172713) (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-91639972226029258530556045972294505423961387619307983324229487200643206078982834114064879198960607359661456053685184041660749765042942845560315155430614172713 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) * (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Int) = (235437006270046387013201297360790966192643437116672363886367958661934252962285744719231622113197984019208340109660310660967208388807591407583199021083389860853164165855964711 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogK : Rat) * L2.lo)) = N3.frac (235437006270046387013201297360790966192643437116672363886367958661934252962285744719231622113197984019208340109660310660967208388807591407583199021083389860853164165855964711) (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-489958830527271772089499114075612535240688885929877159827118294067192823669070449004810663449630209876684710989352361921093746186241096 : Int) * 1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 + (557024314520288382044351858159785233716677886967404319819289963068796393496647790530664540357020255149445663100165031989103865092432571619 : Int) * 6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045) * (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) = (-91639972226029257243829879430428342901508595270204093438703568305939227296423019425145210221704211233826367828968394646441268003661718950730386791911373732823 : Int) * 6583118275890906258632750600661964995124098566904886704536505126058506751823843671701289622661247519194961835547129384215143573687530045 * 1066043762053420809291565199548347426574863092844022835686392364732213250157909066863713382890231436852179837597523457197966157436713884433998044396951437312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) = N3.frac (-91639972226029257243829879430428342901508595270204093438703568305939227296423019425145210221704211233826367828968394646441268003661718950730386791911373732823) (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1020649867098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91639972226029257243829879430428342901508595270204093438703568305939227296423019425145210221704211233826367828968394646441268003661718950730386791911373732823 : Int) * 1020649867098 + (1 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) * (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) = (-91639972224822888061935421930924155957322248791050821852299858168826928443961893286193590086324004317117920316157578930957831162194640112247933131482897644503 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 * 1020649867098 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) / q11EdgeS004G014082F00LogDown)) = N3.frac (-91639972224822888061935421930924155957322248791050821852299858168826928443961893286193590086324004317117920316157578930957831162194640112247933131482897644503) (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91639972224822888061935421930924155957322248791050821852299858168826928443961893286193590086324004317117920316157578930957831162194640112247933131482897644503 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360) * (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Int) = (235437006270161435466753015660359662459851003592034396328938790880917027387856641857032640639698090636108431529761691680501865079416924590156835529974107380400989332924010969 : Int) * 1231280545171701034731757805478341277693966872234846375217783181265706303932384972227588957238217309564267712425139593063650911839404536521267741278478910095360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) / q11EdgeS004G014082F00LogDown)) + ((q11EdgeS004G014082F00LogK : Rat) * L2.hi)) = N3.frac (235437006270161435466753015660359662459851003592034396328938790880917027387856641857032640639698090636108431529761691680501865079416924590156835529974107380400989332924010969) (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2204537289031 : Int) * 117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 ≤ (235437006270046387013201297360790966192643437116672363886367958661934252962285744719231622113197984019208340109660310660967208388807591407583199021083389860853164165855964711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47867208347419995872114852619319992365046757000484028087964587810567531922728756283168467288632963449365714500488854174395408407360199658563893938584256120444999750423412736 rfl
  have hInt115 : (235437006270046387013201297360790966192643437116672363886367958661934252962285744719231622113197984019208340109660310660967208388807591407583199021083389860853164165855964711 : Int) * 1099511627776 < ((2204537289031 : Int)+1) * 117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69556854874673684960915638778379485564446848826356026921665918825642557182151097177867161720443852114243190569352491904825450341972660956333618619254079879555000249576587263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogK : Rat) * L2.lo))) = N3.frac (2204537289031) 1099511627776 := root129_rdn_cert (2204537289031 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2204537289033 : Int)-1) * 117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 < (235437006270161435466753015660359662459851003592034396328938790880917027387856641857032640639698090636108431529761691680501865079416924590156835529974107380400989332924010969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56940257563087631199668392713146979824588441012420944351070476738437912894106164084998056864924096364637701164788340032371690527497013917841097395376269044091690240069074943 rfl
  have hInt119 : (235437006270161435466753015660359662459851003592034396328938790880917027387856641857032640639698090636108431529761691680501865079416924590156835529974107380400989332924010969 : Int) * 1099511627776 ≤ (2204537289033 : Int) * 117424063222093680833030491397699477929493605826840055009630506636210089104879853461035629009076815563608905069841346079220858749332860614897512557838336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60483805659006049633362098684552498104905164814419110658560029897772176210773689376037572144152719198971203905053006046849168221835846697056415162462066955908309759930925056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) / q11EdgeS004G014082F00LogDown)) + ((q11EdgeS004G014082F00LogK : Rat) * L2.hi))) = N3.frac (2204537289033) 1099511627776 := root129_rup_cert (2204537289033 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082F00LogPositive.lo = N3.frac (2204537289031) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G014082F00LogPositive.hi = N3.frac (2204537289033) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2204537289031 : Int) * 1099511627776 = (2204537289031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogK : Rat) * L2.lo))) = q11EdgeS004G014082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2204537289033 : Int) * 1099511627776 = (2204537289033 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082F00LogY * q11EdgeS004G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F00LogY) * q11EdgeS004G014082F00LogP6) / ((1 : Rat) - (q11EdgeS004G014082F00LogY ^ 2))))) + ((q11EdgeS004G014082F00LogUp - q11EdgeS004G014082F00LogDown) / q11EdgeS004G014082F00LogDown)) + ((q11EdgeS004G014082F00LogK : Rat) * L2.hi))) = q11EdgeS004G014082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082F00LogValue : QI := ⟨((2204537289031 : Rat) / 1099511627776), ((2204537289033 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082F00LogValue_exact : logI q11EdgeS004G014082F00LogArgument = q11EdgeS004G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082F00LogArgument q11EdgeS004G014082F00LogK q11EdgeS004G014082F00LogPositive q11EdgeS004G014082F00LogValue q11EdgeS004G014082F00LogK_exact q11EdgeS004G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00LogArgument = N3.frac (233188050389397177613182662450474490900450681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (233188050389397177613182662450474490900450681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233188050389397177613182662450474490900450680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F00LogPositive.lo = N3.frac (2204537289031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082F00LogPositive.hi = N3.frac (2204537289033) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082F00LogValue.lo = N3.frac (2204537289031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082F00LogValue.hi = N3.frac (2204537289033) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2204537289031 : Int) * 1099511627776 = (2204537289031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082F00LogPositive.lo = q11EdgeS004G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2204537289033 : Int) * 1099511627776 = (2204537289033 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082F00LogPositive.hi = q11EdgeS004G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082F00AtanMagnitude : Rat := ((4914383592198072439847 : Rat) / 1326128683550000000000)
def q11EdgeS004G014082F00AtanReduced : Rat := ((1326128683550000000000 : Rat) / 4914383592198072439847)
def q11EdgeS004G014082F00AtanRatio : Rat := ((390131142001927560153 : Rat) / 20983663052342289759388)
def q11EdgeS004G014082F00AtanDown : Rat := ((10221135507 : Rat) / 549755813888)
def q11EdgeS004G014082F00AtanUp : Rat := ((20442271015 : Rat) / 1099511627776)
def q11EdgeS004G014082F00AtanIndex : Nat := 1
theorem q11EdgeS004G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082F00AtanArgument = q11EdgeS004G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082F00AtanArgument = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (0 : Int) * 1326128683550000000000 ≤ (4914383592198072439847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4914383592198072439847 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082F00AtanMagnitude = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4914383592198072439847 : Int) * 1326128683550000000000 = (4914383592198072439847 : Int) * 1326128683550000000000 := rfl
  have hBridge11 : q11EdgeS004G014082F00AtanArgument = q11EdgeS004G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082F00AtanMagnitude = q11EdgeS004G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G014082F00AtanMagnitude = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (1 : Int) * 1326128683550000000000 < (4914383592198072439847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3588254908648072439846 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1326128683550000000000 * (4914383592198072439847 : Int) = (1326128683550000000000 : Int) * 1 * (4914383592198072439847 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082F00AtanMagnitude) = N3.frac (1326128683550000000000) (4914383592198072439847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082F00AtanReduced = N3.frac (1326128683550000000000) (4914383592198072439847) := rfl
  have hInt14 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1326128683550000000000 : Int) * 4914383592198072439847 = (1326128683550000000000 : Int) * 4914383592198072439847 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082F00AtanMagnitude) = q11EdgeS004G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082F00AtanIndex_exact : atIdx q11EdgeS004G014082F00AtanReduced = q11EdgeS004G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G014082F00AtanReduced = N3.frac (1326128683550000000000) (4914383592198072439847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4914383592198072439847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4914383592198072439846 rfl
  have hInt12 : (1 : Int) * 4914383592198072439847 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5694645876201927560153 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4914383592198072439847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4914383592198072439846 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1326128683550000000000 : Int) * 8 < (3 : Int) * 4914383592198072439847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4134121308194217319540 rfl
  have hBridge25 : q11EdgeS004G014082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082F00AtanIndex]
theorem q11EdgeS004G014082F00AtanRatio_exact : (q11EdgeS004G014082F00AtanReduced - (q11EdgeS004G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082F00AtanReduced * ((q11EdgeS004G014082F00AtanIndex : Rat) / 4)) = q11EdgeS004G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G014082F00AtanReduced = N3.frac (1326128683550000000000) (4914383592198072439847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19657534368792289759388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1326128683550000000000 : Int) * 4 - (1 : Int) * 4914383592198072439847) * (19657534368792289759388 : Int) = (390131142001927560153 : Int) * 4914383592198072439847 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082F00AtanReduced - ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (390131142001927560153) (19657534368792289759388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1326128683550000000000 : Int) * (1 : Int) * (4914383592198072439847 : Int) = (331532170887500000000 : Int) * 4914383592198072439847 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082F00AtanReduced * ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (331532170887500000000) (4914383592198072439847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4914383592198072439847 + (331532170887500000000 : Int) * 1) * (4914383592198072439847 : Int) = (5245915763085572439847 : Int) * 1 * 4914383592198072439847 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082F00AtanReduced * ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5245915763085572439847) (4914383592198072439847) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19657534368792289759388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4914383592198072439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20983663052342289759388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5245915763085572439847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (390131142001927560153 : Int) * 4914383592198072439847 * (20983663052342289759388 : Int) = (390131142001927560153 : Int) * 19657534368792289759388 * (5245915763085572439847 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F00AtanReduced - ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F00AtanReduced * ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (390131142001927560153) (20983663052342289759388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082F00AtanRatio = N3.frac (390131142001927560153) (20983663052342289759388) := rfl
  have hInt35 : (20983663052342289759388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20983663052342289759388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (390131142001927560153 : Int) * 20983663052342289759388 = (390131142001927560153 : Int) * 20983663052342289759388 := rfl
  have hBridge38 : ((q11EdgeS004G014082F00AtanReduced - ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F00AtanReduced * ((q11EdgeS004G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082F00AtanDown_exact : rdn q11EdgeS004G014082F00AtanRatio = q11EdgeS004G014082F00AtanDown := by
  have hBridge1 : q11EdgeS004G014082F00AtanRatio = N3.frac (390131142001927560153) (20983663052342289759388) := rfl
  have hInt2 : 0 < (20983663052342289759388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20442271014 : Int) * 20983663052342289759388 ≤ (390131142001927560153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6209620238734838830296 rfl
  have hInt4 : (390131142001927560153 : Int) * 1099511627776 < ((20442271014 : Int)+1) * 20983663052342289759388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14774042813607450929091 rfl
  have hBridge5 : (rdn q11EdgeS004G014082F00AtanRatio) = N3.frac (20442271014) 1099511627776 := root129_rdn_cert (20442271014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20442271014 : Int) * 549755813888 = (10221135507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082F00AtanRatio) = q11EdgeS004G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082F00AtanUp_exact : rup q11EdgeS004G014082F00AtanRatio = q11EdgeS004G014082F00AtanUp := by
  have hBridge1 : q11EdgeS004G014082F00AtanRatio = N3.frac (390131142001927560153) (20983663052342289759388) := rfl
  have hInt2 : 0 < (20983663052342289759388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20442271015 : Int)-1) * 20983663052342289759388 < (390131142001927560153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6209620238734838830295 rfl
  have hInt4 : (390131142001927560153 : Int) * 1099511627776 ≤ (20442271015 : Int) * 20983663052342289759388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14774042813607450929092 rfl
  have hBridge5 : (rup q11EdgeS004G014082F00AtanRatio) = N3.frac (20442271015) 1099511627776 := root129_rup_cert (20442271015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F00AtanUp = N3.frac (20442271015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20442271015 : Int) * 1099511627776 = (20442271015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082F00AtanRatio) = q11EdgeS004G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082F00AtanH0 : Rat := ((88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623 : Rat) / (35 * 2 ^ 390))
def q11EdgeS004G014082F00AtanH1 : Rat := ((291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299 : Rat) / (105 * 2 ^ 312))
def q11EdgeS004G014082F00AtanH2 : Rat := ((193201196337526410620749573194917741256697671111544104086493853944414463 : Rat) / (35 * 2 ^ 234))
def q11EdgeS004G014082F00AtanH3 : Rat := ((91319301250986038588842441333961767215110406085 : Rat) / (7 * 2 ^ 156))
def q11EdgeS004G014082F00AtanH4 : Rat := ((302145978130978011374413 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F00AtanP1 : Rat := ((104471611052456147049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082F00AtanP2 : Rat := ((10914317515895677380875499241226311408401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082F00AtanP3 : Rat := ((1140236334423662568469624043794858736982386718337949149958649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082F00AtanP4 : Rat := ((119122326837787189877559812776383075501024344987099282352380649900854444213376801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082F00AtanP5 : Rat := ((12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082F00AtanP6 : Rat := ((1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082F00AtanH6_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 6 0 = q11EdgeS004G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082F00AtanH5_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 5 1 = q11EdgeS004G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104471611052456147049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH6)) = q11EdgeS004G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 5 0 q11EdgeS004G014082F00AtanH6 q11EdgeS004G014082F00AtanH5 q11EdgeS004G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b44a43ae52c43aa1 : q11EdgeS004G014082F00AtanH4 = N3.frac (302145978130978011374413) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanH4_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 4 2 = q11EdgeS004G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH4 = N3.frac (302145978130978011374413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b44a43ae52c43aa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-104471611052456147049 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-9497419186586922459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH5) = N3.frac (-9497419186586922459) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-9497419186586922459 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302145978130978011374413 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH5)) = N3.frac (302145978130978011374413) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302145978130978011374413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302145978130978011374413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH5)) = q11EdgeS004G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 4 1 q11EdgeS004G014082F00AtanH5 q11EdgeS004G014082F00AtanH4 q11EdgeS004G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d7ed176eaf8d6b0 : q11EdgeS004G014082F00AtanH3 = N3.frac (91319301250986038588842441333961767215110406085) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanH3_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 3 3 = q11EdgeS004G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH3 = N3.frac (91319301250986038588842441333961767215110406085) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d7ed176eaf8d6b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH4 = N3.frac (302145978130978011374413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b44a43ae52c43aa1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-104471611052456147049 : Int) * (302145978130978011374413 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-3507297456484828412551530115131644769339693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH4) = N3.frac (-3507297456484828412551530115131644769339693) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-3507297456484828412551530115131644769339693 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91319301250986038588842441333961767215110406085 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH4)) = N3.frac (91319301250986038588842441333961767215110406085) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91319301250986038588842441333961767215110406085 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91319301250986038588842441333961767215110406085 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH4)) = q11EdgeS004G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 3 2 q11EdgeS004G014082F00AtanH4 q11EdgeS004G014082F00AtanH3 q11EdgeS004G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6749f4e3b3f7b54 : q11EdgeS004G014082F00AtanH2 = N3.frac (193201196337526410620749573194917741256697671111544104086493853944414463) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanH2_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 2 4 = q11EdgeS004G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH2 = N3.frac (193201196337526410620749573194917741256697671111544104086493853944414463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6749f4e3b3f7b54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH3 = N3.frac (91319301250986038588842441333961767215110406085) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d7ed176eaf8d6b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-104471611052456147049 : Int) * (91319301250986038588842441333961767215110406085 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-9540274521875085484718189767794282386676021845343891611364864393165 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH3) = N3.frac (-9540274521875085484718189767794282386676021845343891611364864393165) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-9540274521875085484718189767794282386676021845343891611364864393165 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193201196337526410620749573194917741256697671111544104086493853944414463 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH3)) = N3.frac (193201196337526410620749573194917741256697671111544104086493853944414463) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193201196337526410620749573194917741256697671111544104086493853944414463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193201196337526410620749573194917741256697671111544104086493853944414463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH3)) = q11EdgeS004G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 2 3 q11EdgeS004G014082F00AtanH3 q11EdgeS004G014082F00AtanH2 q11EdgeS004G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_122d6fb044afeca4 : q11EdgeS004G014082F00AtanH1 = N3.frac (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanH1_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 1 5 = q11EdgeS004G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH1 = N3.frac (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_122d6fb044afeca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH2 = N3.frac (193201196337526410620749573194917741256697671111544104086493853944414463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6749f4e3b3f7b54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-104471611052456147049 : Int) * (193201196337526410620749573194917741256697671111544104086493853944414463 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-20184040238643274237721223571678668423684964015791440343430693068581766818652826743330369687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH2) = N3.frac (-20184040238643274237721223571678668423684964015791440343430693068581766818652826743330369687) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-20184040238643274237721223571678668423684964015791440343430693068581766818652826743330369687 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH2)) = N3.frac (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH2)) = q11EdgeS004G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 1 4 q11EdgeS004G014082F00AtanH2 q11EdgeS004G014082F00AtanH1 q11EdgeS004G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_615689764c8a69ba : q11EdgeS004G014082F00AtanH0 = N3.frac (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanH0_exact : hsum (-q11EdgeS004G014082F00AtanDown ^ 2) 0 6 = q11EdgeS004G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge8 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (-104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F00AtanH0 = N3.frac (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_615689764c8a69ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F00AtanH1 = N3.frac (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_122d6fb044afeca4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-104471611052456147049 : Int) * (291968925446595995504731210219653417163067454023901246570166802740238357833615991718221856714299 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-10167488006220114334497728396772526563727525954688867504759120323910330822624150685998578987774331718100025441651217 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH1) = N3.frac (-10167488006220114334497728396772526563727525954688867504759120323910330822624150685998578987774331718100025441651217) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-10167488006220114334497728396772526563727525954688867504759120323910330822624150685998578987774331718100025441651217 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH1)) = N3.frac (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F00AtanDown ^ 2)) * q11EdgeS004G014082F00AtanH1)) = q11EdgeS004G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F00AtanDown ^ 2) 0 5 q11EdgeS004G014082F00AtanH1 q11EdgeS004G014082F00AtanH0 q11EdgeS004G014082F00AtanH1_exact hBridge33
theorem q11EdgeS004G014082F00AtanP0_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd72eb805d356de3 : q11EdgeS004G014082F00AtanP1 = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP1_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP1 = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd72eb805d356de3
  have hBridge2 : q11EdgeS004G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP0 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104471611052456147049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104471611052456147049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP0 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 0 q11EdgeS004G014082F00AtanP0 q11EdgeS004G014082F00AtanP1 q11EdgeS004G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d82a7f0e57bc0f1 : q11EdgeS004G014082F00AtanP2 = N3.frac (10914317515895677380875499241226311408401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP2_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP2 = N3.frac (10914317515895677380875499241226311408401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d82a7f0e57bc0f1
  have hBridge2 : q11EdgeS004G014082F00AtanP1 = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd72eb805d356de3
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104471611052456147049 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10914317515895677380875499241226311408401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP1 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (10914317515895677380875499241226311408401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10914317515895677380875499241226311408401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10914317515895677380875499241226311408401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP1 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 1 q11EdgeS004G014082F00AtanP1 q11EdgeS004G014082F00AtanP2 q11EdgeS004G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc58a69d8250e4bc : q11EdgeS004G014082F00AtanP3 = N3.frac (1140236334423662568469624043794858736982386718337949149958649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP3_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP3 = N3.frac (1140236334423662568469624043794858736982386718337949149958649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dc58a69d8250e4bc
  have hBridge2 : q11EdgeS004G014082F00AtanP2 = N3.frac (10914317515895677380875499241226311408401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d82a7f0e57bc0f1
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10914317515895677380875499241226311408401 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1140236334423662568469624043794858736982386718337949149958649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP2 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (1140236334423662568469624043794858736982386718337949149958649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140236334423662568469624043794858736982386718337949149958649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1140236334423662568469624043794858736982386718337949149958649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP2 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 2 q11EdgeS004G014082F00AtanP2 q11EdgeS004G014082F00AtanP3 q11EdgeS004G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67f12190df288c8a : q11EdgeS004G014082F00AtanP4 = N3.frac (119122326837787189877559812776383075501024344987099282352380649900854444213376801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP4_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP4 = N3.frac (119122326837787189877559812776383075501024344987099282352380649900854444213376801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67f12190df288c8a
  have hBridge2 : q11EdgeS004G014082F00AtanP3 = N3.frac (1140236334423662568469624043794858736982386718337949149958649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dc58a69d8250e4bc
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140236334423662568469624043794858736982386718337949149958649 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (119122326837787189877559812776383075501024344987099282352380649900854444213376801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP3 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (119122326837787189877559812776383075501024344987099282352380649900854444213376801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119122326837787189877559812776383075501024344987099282352380649900854444213376801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (119122326837787189877559812776383075501024344987099282352380649900854444213376801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP3 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 3 q11EdgeS004G014082F00AtanP3 q11EdgeS004G014082F00AtanP4 q11EdgeS004G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6dfaaff0a26a3160 : q11EdgeS004G014082F00AtanP5 = N3.frac (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP5_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP5 = N3.frac (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6dfaaff0a26a3160
  have hBridge2 : q11EdgeS004G014082F00AtanP4 = N3.frac (119122326837787189877559812776383075501024344987099282352380649900854444213376801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67f12190df288c8a
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119122326837787189877559812776383075501024344987099282352380649900854444213376801 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP4 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP4 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 4 q11EdgeS004G014082F00AtanP4 q11EdgeS004G014082F00AtanP5 q11EdgeS004G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a34f9d4a6e519f6 : q11EdgeS004G014082F00AtanP6 = N3.frac (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanP6_exact : (q11EdgeS004G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G014082F00AtanP6 = N3.frac (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a34f9d4a6e519f6
  have hBridge2 : q11EdgeS004G014082F00AtanP5 = N3.frac (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6dfaaff0a26a3160
  have hBridge3 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221135507 : Int) * (10221135507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104471611052456147049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F00AtanDown ^ 2) = (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanDown) := pow_two q11EdgeS004G014082F00AtanDown
  have hBridge10 : (q11EdgeS004G014082F00AtanDown ^ 2) = N3.frac (104471611052456147049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12444901397060861695093570391592884495017505033858638635069262143408104069902510146898471606101210249 : Int) * (104471611052456147049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F00AtanP5 * (q11EdgeS004G014082F00AtanDown ^ 2)) = N3.frac (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F00AtanP5 * (q11EdgeS004G014082F00AtanDown ^ 2)) = q11EdgeS004G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F00AtanDown ^ 2) 5 q11EdgeS004G014082F00AtanP5 q11EdgeS004G014082F00AtanP6 q11EdgeS004G014082F00AtanP5_exact hBridge19
def q11EdgeS004G014082F00AtanSeries : QI := ⟨((3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247 : Rat) / (455 * 2 ^ 507)), ((3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS004G014082F00AtanShifted : QI := ⟨((4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503 : Rat) / (43392181396484375 * 2 ^ 507)), ((4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS004G014082F00AtanPositive : QI := ⟨((23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Rat) / (43392181396484375 * 2 ^ 507)), ((23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS004G014082F00AtanValue : QI := ⟨((359328005355 : Rat) / 274877906944), ((718656010711 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1e5ade5b37d45650 : q11EdgeS004G014082F00AtanSeries.lo = N3.frac (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76752a9f4621400d : q11EdgeS004G014082F00AtanSeries.hi = N3.frac (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanSeries_exact : atser q11EdgeS004G014082F00AtanRatio = q11EdgeS004G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082F00AtanRatio q11EdgeS004G014082F00AtanDown q11EdgeS004G014082F00AtanUp q11EdgeS004G014082F00AtanH0 q11EdgeS004G014082F00AtanP6 q11EdgeS004G014082F00AtanSeries
    q11EdgeS004G014082F00AtanDown_exact q11EdgeS004G014082F00AtanUp_exact q11EdgeS004G014082F00AtanH0_exact q11EdgeS004G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00AtanDown = N3.frac (10221135507) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082F00AtanUp = N3.frac (20442271015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082F00AtanH0 = N3.frac (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_615689764c8a69ba
  have hBridge7 : q11EdgeS004G014082F00AtanP6 = N3.frac (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a34f9d4a6e519f6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10221135507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10221135507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (10221135507 : Int) * (88250326391917413321170552095924922396814888439887911668699418105186506437331127618881957831954436703688746672845616623 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (902018544588766271108611124830451494316304199939182169057023242905160461803889258821702742837866232198257086494150444794654732861 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) = N3.frac (902018544588766271108611124830451494316304199939182169057023242905160461803889258821702742837866232198257086494150444794654732861) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10221135507 : Int) * (1300138898339910464029146192032089229607229086500531876357713384823303525932916281099431429487071681605737429398409905201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) = N3.frac (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat)) = N3.frac (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((902018544588766271108611124830451494316304199939182169057023242905160461803889258821702742837866232198257086494150444794654732861 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) - ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat))) = N3.frac (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((902018544588766271108611124830451494316304199939182169057023242905160461803889258821702742837866232198257086494150444794654732861 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13288895857853922199089152426273027708130724879913760735825158110946622589951225900803791581442075162314601614542993131390445071907 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (3544038902054849887422357922539763089398305845702555249874421660544777397947221146067232710798648886428227424978993075000349435322577952151134524779777737 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) + ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat))) = N3.frac (3544038902054849887422357922539763089398305845702555249874421660544777397947221146067232710798648886428227424978993075000349435322577952151134524779777737) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20442271015 : Int) * 549755813888 - (10221135507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G014082F00AtanUp - q11EdgeS004G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((3544038902054849887422357922539763089398305845702555249874421660544777397947221146067232710798648886428227424978993075000349435322577952151134524779777737 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) + ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F00AtanUp - q11EdgeS004G014082F00AtanDown)) = N3.frac (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082F00AtanSeries.lo = N3.frac (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e5ade5b37d45650
  have hBridge52 : q11EdgeS004G014082F00AtanSeries.hi = N3.frac (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76752a9f4621400d
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) - ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat))) = q11EdgeS004G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanH0) + ((q11EdgeS004G014082F00AtanDown * q11EdgeS004G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F00AtanUp - q11EdgeS004G014082F00AtanDown)) = q11EdgeS004G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7b616a69b6f0aa4 : q11EdgeS004G014082F00AtanShifted.lo = N3.frac (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fd0dee29b9b2fa2 : q11EdgeS004G014082F00AtanShifted.hi = N3.frac (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanShifted_exact : atanS q11EdgeS004G014082F00AtanReduced = q11EdgeS004G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082F00AtanReduced q11EdgeS004G014082F00AtanRatio q11EdgeS004G014082F00AtanIndex q11EdgeS004G014082F00AtanSeries q11EdgeS004G014082F00AtanShifted
    q11EdgeS004G014082F00AtanIndex_exact q11EdgeS004G014082F00AtanRatio_exact q11EdgeS004G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082F00AtanSeries.lo = N3.frac (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e5ade5b37d45650
  have hBridge9 : q11EdgeS004G014082F00AtanSeries.hi = N3.frac (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76752a9f4621400d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (3544038902054849887421427699829713314844369605032716137934852509803183434695713384999466447217352300615171159568292129738987413209559942631937193624744247 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082F00AtanSeries.lo) = N3.frac (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (3544038902228238021015348213711470455066749530897332124253396498635709577711569796111543423341952020814688465857621157722546702585447682245626244727819977 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082F00AtanSeries.hi) = N3.frac (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082F00AtanShifted.lo = N3.frac (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7b616a69b6f0aa4
  have hBridge21 : q11EdgeS004G014082F00AtanShifted.hi = N3.frac (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fd0dee29b9b2fa2
  have hInt22 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082F00AtanSeries.lo) = q11EdgeS004G014082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082F00AtanSeries.hi) = q11EdgeS004G014082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4359fdd6b608a3b7 : q11EdgeS004G014082F00AtanPositive.lo = N3.frac (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6315caaf9d50e2f0 : q11EdgeS004G014082F00AtanPositive.hi = N3.frac (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F00AtanPositive_exact : atanP q11EdgeS004G014082F00AtanMagnitude = q11EdgeS004G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082F00AtanMagnitude q11EdgeS004G014082F00AtanReduced q11EdgeS004G014082F00AtanShifted q11EdgeS004G014082F00AtanPositive
    q11EdgeS004G014082F00AtanReduced_exact q11EdgeS004G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00AtanMagnitude = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (1 : Int) * 1326128683550000000000 < (4914383592198072439847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3588254908648072439846 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082F00AtanShifted.lo = N3.frac (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7b616a69b6f0aa4
  have hBridge24 : q11EdgeS004G014082F00AtanShifted.hi = N3.frac (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fd0dee29b9b2fa2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (4791958532168258833014127066443802023677162204861341536289863625103783136769751702096897076346620068198943366167254498695322380429366834145730086476349799534794302855801 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F00AtanShifted.hi) = N3.frac (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (4791958532151723251999951169619013000731613550138069714736753649827253602458946363269009098676921714207213571985101717761132148119733012974461368029089852656089115354503 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F00AtanShifted.lo) = N3.frac (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082F00AtanPositive.lo = N3.frac (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4359fdd6b608a3b7
  have hBridge46 : q11EdgeS004G014082F00AtanPositive.hi = N3.frac (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6315caaf9d50e2f0
  have hInt47 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F00AtanShifted.hi) = q11EdgeS004G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F00AtanShifted.lo) = q11EdgeS004G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082F00AtanValue_exact : atanI q11EdgeS004G014082F00AtanArgument = q11EdgeS004G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082F00AtanArgument q11EdgeS004G014082F00AtanMagnitude q11EdgeS004G014082F00AtanPositive q11EdgeS004G014082F00AtanValue
    q11EdgeS004G014082F00AtanMagnitude_exact q11EdgeS004G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00AtanArgument = N3.frac (4914383592198072439847) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (0 : Int) * 1326128683550000000000 ≤ (4914383592198072439847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4914383592198072439847 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F00AtanPositive.lo = N3.frac (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4359fdd6b608a3b7
  have hBridge10 : q11EdgeS004G014082F00AtanPositive.hi = N3.frac (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6315caaf9d50e2f0
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1437312021420 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7873986305245221624592302805015429167733885981029615930355648341745275277473392583471295091334463116566987872020624142434069101364035353513580873510179312747786948050944 rfl
  have hInt13 : (23766789320455262673522144619982717143740955512759109258138529592561908390545270656016223814815843620798793802883917739322341089548404156284825187921208478735561747555719 : Int) * 1099511627776 < ((1437312021420 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10307077251795117130974119461299971396945949601851176052248081791112889729412922388109367652907314123467844174830448029309019908992139620110253111513820687252213051949055 rfl
  have hBridge14 : (rdn q11EdgeS004G014082F00AtanPositive.lo) = N3.frac (1437312021420) 1099511627776 := root129_rdn_cert (1437312021420 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1437312021422 : Int)-1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) < (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7873986445274798049535966475473319805870726985964351269278548967883318636450912593951280934351847487739192958515626523756012146552916028221844622009688305433876273037311 rfl
  have hInt17 : (23766789320471798254627225834592707860464336278813958082515038745752841884769094645508402617519973549648426910787279406456705482092293338314809351420249300482386104982137 : Int) * 1099511627776 ≤ (1437312021422 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10307077111765540706030455790842080758809108596916440713325181164974846370435402377629381809889929752295639088335445647987076863803258945401989363014311694566123726962688 rfl
  have hBridge18 : (rup q11EdgeS004G014082F00AtanPositive.hi) = N3.frac (1437312021422) 1099511627776 := root129_rup_cert (1437312021422 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082F00AtanValue.lo = N3.frac (359328005355) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G014082F00AtanValue.hi = N3.frac (718656010711) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1437312021420 : Int) * 274877906944 = (359328005355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082F00AtanPositive.lo) = q11EdgeS004G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1437312021422 : Int) * 549755813888 = (718656010711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082F00AtanPositive.hi) = q11EdgeS004G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082F00 : EV := ⟨⟨((1027695665909 : Rat) / 1099511627776), ((513847832957 : Rat) / 549755813888)⟩, ⟨((2204537289031 : Rat) / 2199023255552), ((2204537289033 : Rat) / 2199023255552)⟩, ⟨((359328005355 : Rat) / 274877906944), ((718656010711 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082F00AtU_exact : edge q11EdgeS004G014082F00U q11EdgeS004G014082Y = q11EdgeS004G014082F00 := by
  refine q11Edge082_exact q11EdgeS004G014082F00U q11EdgeS004G014082Y q11EdgeS004G014082F00LogArgument q11EdgeS004G014082F00AtanArgument q11EdgeS004G014082F00LogValue q11EdgeS004G014082F00AtanValue q11EdgeS004G014082F00
    q11EdgeS004G014082F00LogArgument_exact q11EdgeS004G014082F00AtanArgument_exact q11EdgeS004G014082F00LogValue_exact q11EdgeS004G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F00U = N3.frac (14743150776594217319541) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (14743150776594217319541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14743150776594217319541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082F00LogValue.lo = N3.frac (2204537289031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082F00LogValue.hi = N3.frac (2204537289033) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2204537289031 : Int) * (2199023255552 : Int) = (2204537289031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) = N3.frac (2204537289031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2204537289033 : Int) * (2199023255552 : Int) = (2204537289033 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) = N3.frac (2204537289033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082F00AtanValue.lo = N3.frac (359328005355) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G014082F00AtanValue.hi = N3.frac (718656010711) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2204537289031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (5514033479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (5514033479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14743150776594217319541 : Int) * (5514033479 : Int) * (12322518988333324222053839011840000 : Int) = (81294226968085363897750714913139 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (81294226968085363897750714913139) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (359328005355 : Int) * (2406741989908852387119890432 : Int) = (2233664881425344533173046875 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.lo) = N3.frac (2233664881425344533173046875) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((81294226968085363897750714913139 : Int) * 2406741989908852387119890432 + (2233664881425344533173046875 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (11517658419865849373743750714913139 : Int) * 12322518988333324222053839011840000 * 2406741989908852387119890432 := rfl
  have hBridge57 : ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.lo)) = N3.frac (11517658419865849373743750714913139) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2204537289033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (5514033481 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (5514033481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14743150776594217319541 : Int) * (5514033481 : Int) * (12322518988333324222053839011840000 : Int) = (81294226997571665450939149552221 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (81294226997571665450939149552221) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (718656010711 : Int) * (4813483979817704774239780864 : Int) = (4467329762856905294550234375 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.hi) = N3.frac (4467329762856905294550234375) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((81294226997571665450939149552221 : Int) * 4813483979817704774239780864 + (4467329762856905294550234375 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (11517658419911249219499539149552221 : Int) * 12322518988333324222053839011840000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.hi)) = N3.frac (11517658419911249219499539149552221) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1027695665909 : Int) * 12322518988333324222053839011840000 ≤ (11517658419865849373743750714913139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3139462038602076738917844977188864 rfl
  have hInt80 : (11517658419865849373743750714913139 : Int) * 1099511627776 < ((1027695665909 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9183056949731247483135994034651135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.lo))) = N3.frac (1027695665909) 1099511627776 := root129_rdn_cert (1027695665909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1027695665914 : Int)-1) * 12322518988333324222053839011840000 < (11517658419911249219499539149552221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3767044392995046594994521816170495 rfl
  have hInt84 : (11517658419911249219499539149552221 : Int) * 1099511627776 ≤ (1027695665914 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8555474595338277627059317195669504 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.hi))) = N3.frac (1027695665914) 1099511627776 := root129_rup_cert (1027695665914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082F00.g.lo = N3.frac (1027695665909) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1027695665909 : Int) * 1099511627776 = (1027695665909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.lo))) = q11EdgeS004G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082F00.g.hi = N3.frac (513847832957) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1027695665914 : Int) * 549755813888 = (513847832957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F00AtanValue.hi))) = q11EdgeS004G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082F00.l.lo = N3.frac (2204537289031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2204537289031 : Int) * 2199023255552 = (2204537289031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.lo) = q11EdgeS004G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082F00.l.hi = N3.frac (2204537289033) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2204537289033 : Int) * 2199023255552 = (2204537289033 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F00LogValue.hi) = q11EdgeS004G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082F00.a.lo = N3.frac (359328005355) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (359328005355 : Int) * 274877906944 = (359328005355 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G014082F00AtanValue.lo = q11EdgeS004G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082F00.a.hi = N3.frac (718656010711) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (718656010711 : Int) * 549755813888 = (718656010711 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082F00AtanValue.hi = q11EdgeS004G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082F00_exact : edge (q11EdgeS004G014082X + frequencyEdge 0) q11EdgeS004G014082Y = q11EdgeS004G014082F00 := by
  rw [q11EdgeS004G014082F00U_exact]
  exact q11EdgeS004G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
