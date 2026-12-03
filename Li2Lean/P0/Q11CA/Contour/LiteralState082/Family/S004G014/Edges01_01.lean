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
def q11EdgeS004G014082P01U : Rat := ((4919986009337788827583 : Rat) / 2801816433096365522500)
def q11EdgeS004G014082P01LogArgument : Rat := ((28163151224081206783879472864533897701621889 : Rat) / 7850175324768840498039548798926698006250000)
def q11EdgeS004G014082P01AtanArgument : Rat := ((4919986009337788827583 : Rat) / 1989193025325000000000)
theorem q11EdgeS004G014082P01U_exact : q11EdgeS004G014082X - pinnedEdge 1 = q11EdgeS004G014082P01U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (12 : Int) * 5603632866192731045000) * (2801816433096365522500 : Int) = (4919986009337788827583 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 1) = N3.frac (4919986009337788827583) (2801816433096365522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P01U = N3.frac (4919986009337788827583) (2801816433096365522500) := rfl
  have hInt9 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4919986009337788827583 : Int) * 2801816433096365522500 = (4919986009337788827583 : Int) * 2801816433096365522500 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 1) = q11EdgeS004G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P01LogArgument_exact : q11EdgeS004G014082P01U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P01LogArgument := by
  have hBridge1 : q11EdgeS004G014082P01U = N3.frac (4919986009337788827583) (2801816433096365522500) := rfl
  have hInt2 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4919986009337788827583 : Int) * (4919986009337788827583 : Int) * (7850175324768840498039548798926698006250000 : Int) = (24206262332079580692523847864533897701621889 : Int) * 2801816433096365522500 * 2801816433096365522500 := rfl
  have hBridge6 : (q11EdgeS004G014082P01U * q11EdgeS004G014082P01U) = N3.frac (24206262332079580692523847864533897701621889) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01U ^ 2) = (q11EdgeS004G014082P01U * q11EdgeS004G014082P01U) := pow_two q11EdgeS004G014082P01U
  have hBridge8 : (q11EdgeS004G014082P01U ^ 2) = N3.frac (24206262332079580692523847864533897701621889) (7850175324768840498039548798926698006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24206262332079580692523847864533897701621889 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 7850175324768840498039548798926698006250000) * (7850175324768840498039548798926698006250000 : Int) = (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P01U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P01LogArgument = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := rfl
  have hInt23 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 = (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P01U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P01AtanArgument_exact : q11EdgeS004G014082P01U / q11EdgeS004G014082Y = q11EdgeS004G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P01U = N3.frac (4919986009337788827583) (2801816433096365522500) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4919986009337788827583 : Int) * 1120726573238546209 * (1989193025325000000000 : Int) = (4919986009337788827583 : Int) * 2801816433096365522500 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P01U / q11EdgeS004G014082Y) = N3.frac (4919986009337788827583) (1989193025325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P01AtanArgument = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hInt10 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919986009337788827583 : Int) * 1989193025325000000000 = (4919986009337788827583 : Int) * 1989193025325000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P01U / q11EdgeS004G014082Y) = q11EdgeS004G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P01LogK : Int := 2
def q11EdgeS004G014082P01LogDown : Rat := ((246536788707 : Rat) / 274877906944)
def q11EdgeS004G014082P01LogUp : Rat := ((986147154829 : Rat) / 1099511627776)
def q11EdgeS004G014082P01LogY : Rat := ((-28341118237 : Rat) / 521414695651)
theorem q11EdgeS004G014082P01LogK_exact : logRed q11EdgeS004G014082P01LogArgument = q11EdgeS004G014082P01LogK := by
  have hBridge1 : q11EdgeS004G014082P01LogArgument = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := rfl
  have hInt2 : (7850175324768840498039548798926698006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3026516001735166112184666729558558800372991 : Int) * 28163151224081206783879472864533897701621889 + (10857875692283217175720119328279608837547336 : Int) * 7850175324768840498039548798926698006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P01LogArgument.num = (28163151224081206783879472864533897701621889 : Int) ∧ q11EdgeS004G014082P01LogArgument.den = (7850175324768840498039548798926698006250000 : Nat) := N3.canonical hInt2 (-3026516001735166112184666729558558800372991) (10857875692283217175720119328279608837547336) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 28163151224081206783879472864533897701621889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28163151224081206783879472864533897701621889 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28163151224081206783879472864533897701621889 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7850175324768840498039548798926698006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7850175324768840498039548798926698006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7850175324768840498039548798926698006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28163151224081206783879472864533897701621889 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P01LogArgument / pow2z (2 : Int)) = N3.frac (28163151224081206783879472864533897701621889) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28163151224081206783879472864533897701621889 : Int) * 3 ≤ (4 : Int) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41113351524057827616994362189225474995134333 rfl
  have hBridge42 : (q11EdgeS004G014082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt45 : (2 : Int) * 31400701299075361992158195195706792025000000 ≤ (28163151224081206783879472864533897701621889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21688051074092896367322028202188109054865667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28163151224081206783879472864533897701621889 : Int) - (Nat.log2 7850175324768840498039548798926698006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G014082P01LogDown_exact : rdn (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK) = q11EdgeS004G014082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogArgument = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := rfl
  have hInt10 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28163151224081206783879472864533897701621889 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK) = N3.frac (28163151224081206783879472864533897701621889) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31400701299075361992158195195706792025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (986147154828 : Int) * 31400701299075361992158195195706792025000000 ≤ (28163151224081206783879472864533897701621889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4122865232798805946775805471277682961988864 rfl
  have hInt18 : (28163151224081206783879472864533897701621889 : Int) * 1099511627776 < ((986147154828 : Int)+1) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27277836066276556045382389724429109063011135 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK)) = N3.frac (986147154828) 1099511627776 := root129_rdn_cert (986147154828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P01LogDown = N3.frac (246536788707) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986147154828 : Int) * 274877906944 = (246536788707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK)) = q11EdgeS004G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P01LogUp_exact : rup (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK) = q11EdgeS004G014082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogArgument = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := rfl
  have hInt10 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28163151224081206783879472864533897701621889 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (28163151224081206783879472864533897701621889 : Int) * 7850175324768840498039548798926698006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK) = N3.frac (28163151224081206783879472864533897701621889) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31400701299075361992158195195706792025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((986147154829 : Int)-1) * 31400701299075361992158195195706792025000000 < (28163151224081206783879472864533897701621889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4122865232798805946775805471277682961988863 rfl
  have hInt18 : (28163151224081206783879472864533897701621889 : Int) * 1099511627776 ≤ (986147154829 : Int) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27277836066276556045382389724429109063011136 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK)) = N3.frac (986147154829) 1099511627776 := root129_rup_cert (986147154829 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P01LogUp = N3.frac (986147154829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986147154829 : Int) * 1099511627776 = (986147154829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P01LogArgument / pow2z q11EdgeS004G014082P01LogK)) = q11EdgeS004G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P01LogY_exact : logCoordinate q11EdgeS004G014082P01LogDown = q11EdgeS004G014082P01LogY := by
  have hBridge1 : q11EdgeS004G014082P01LogDown = N3.frac (246536788707) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((246536788707 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-28341118237 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P01LogDown - (1 : Rat)) = N3.frac (-28341118237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((246536788707 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (521414695651 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P01LogDown + (1 : Rat)) = N3.frac (521414695651) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28341118237 : Int) * 274877906944 * (521414695651 : Int) = (-28341118237 : Int) * 274877906944 * (521414695651 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P01LogDown - (1 : Rat)) / (q11EdgeS004G014082P01LogDown + (1 : Rat))) = N3.frac (-28341118237) (521414695651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P01LogDown = ((q11EdgeS004G014082P01LogDown - (1 : Rat)) / (q11EdgeS004G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P01LogDown = N3.frac (-28341118237) (521414695651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt23 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28341118237 : Int) * 521414695651 = (-28341118237 : Int) * 521414695651 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P01LogDown = q11EdgeS004G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P01LogH0 : Rat := ((5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108 : Rat) / 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465)
def q11EdgeS004G014082P01LogH1 : Rat := ((6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347 : Rat) / 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465)
def q11EdgeS004G014082P01LogH2 : Rat := ((13955662579056121462547863574263525474159426225032446923999759090535606368 : Rat) / 69631033685768154689946211169533276934490431270560352097441508967375754465)
def q11EdgeS004G014082P01LogH3 : Rat := ((7334448644446883288679507728609255887062117332255 : Rat) / 51223152526027257060649267116702620246706637847493)
def q11EdgeS004G014082P01LogH4 : Rat := ((2997835104095387067345332 : Rat) / 26915455199241670873066299)
def q11EdgeS004G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P01LogP1 : Rat := ((803218982923613988169 : Rat) / 271873284840824958313801)
def q11EdgeS004G014082P01LogP2 : Rat := ((645160734528844899529191247057445671972561 : Rat) / 73915083010140342078858971308373189389187067601)
def q11EdgeS004G014082P01LogP3 : Rat := ((518205349010510528863957175567782446291960361289527210346630809 : Rat) / 20095536417249106692625169168696472419766358231041948657270276758261401)
def q11EdgeS004G014082P01LogP4 : Rat := ((416232373377798683384495486513954364273482548386394808207803015975513080412736898721 : Rat) / 5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201)
def q11EdgeS004G014082P01LogP5 : Rat := ((334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849 : Rat) / 1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001)
def q11EdgeS004G014082P01LogP6 : Rat := ((268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481 : Rat) / 403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801)
theorem q11EdgeS004G014082P01LogH6_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 6 0 = q11EdgeS004G014082P01LogH6 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P01LogH5_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 5 1 = q11EdgeS004G014082P01LogH5 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 271873284840824958313801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH6)) = q11EdgeS004G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 5 0 q11EdgeS004G014082P01LogH6 q11EdgeS004G014082P01LogH5 q11EdgeS004G014082P01LogH6_exact hBridge32
theorem q11EdgeS004G014082P01LogH4_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 4 2 = q11EdgeS004G014082P01LogH4 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH4 = N3.frac (2997835104095387067345332) (26915455199241670873066299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2990606133249074541451811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (1 : Int) * (2990606133249074541451811 : Int) = (803218982923613988169 : Int) * 271873284840824958313801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH5) = N3.frac (803218982923613988169) (2990606133249074541451811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2990606133249074541451811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26915455199241670873066299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2990606133249074541451811 + (803218982923613988169 : Int) * 9) * (26915455199241670873066299 : Int) = (2997835104095387067345332 : Int) * 9 * 2990606133249074541451811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH5)) = N3.frac (2997835104095387067345332) (26915455199241670873066299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26915455199241670873066299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26915455199241670873066299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2997835104095387067345332 : Int) * 26915455199241670873066299 = (2997835104095387067345332 : Int) * 26915455199241670873066299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH5)) = q11EdgeS004G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 4 1 q11EdgeS004G014082P01LogH5 q11EdgeS004G014082P01LogH4 q11EdgeS004G014082P01LogH5_exact hBridge32
theorem q11EdgeS004G014082P01LogH3_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 3 3 = q11EdgeS004G014082P01LogH3 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH3 = N3.frac (7334448644446883288679507728609255887062117332255) (51223152526027257060649267116702620246706637847493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH4 = N3.frac (2997835104095387067345332) (26915455199241670873066299) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26915455199241670873066299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7317593218003893865807038159528945749529519692499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (2997835104095387067345332 : Int) * (7317593218003893865807038159528945749529519692499 : Int) = (2407918063284203267495652725758591076085377108 : Int) * 271873284840824958313801 * 26915455199241670873066299 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH4) = N3.frac (2407918063284203267495652725758591076085377108) (7317593218003893865807038159528945749529519692499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7317593218003893865807038159528945749529519692499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51223152526027257060649267116702620246706637847493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7317593218003893865807038159528945749529519692499 + (2407918063284203267495652725758591076085377108 : Int) * 7) * (51223152526027257060649267116702620246706637847493 : Int) = (7334448644446883288679507728609255887062117332255 : Int) * 7 * 7317593218003893865807038159528945749529519692499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH4)) = N3.frac (7334448644446883288679507728609255887062117332255) (51223152526027257060649267116702620246706637847493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51223152526027257060649267116702620246706637847493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51223152526027257060649267116702620246706637847493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7334448644446883288679507728609255887062117332255 : Int) * 51223152526027257060649267116702620246706637847493 = (7334448644446883288679507728609255887062117332255 : Int) * 51223152526027257060649267116702620246706637847493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH4)) = q11EdgeS004G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 3 2 q11EdgeS004G014082P01LogH4 q11EdgeS004G014082P01LogH3 q11EdgeS004G014082P01LogH4_exact hBridge32
theorem q11EdgeS004G014082P01LogH2_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 2 4 = q11EdgeS004G014082P01LogH2 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH2 = N3.frac (13955662579056121462547863574263525474159426225032446923999759090535606368) (69631033685768154689946211169533276934490431270560352097441508967375754465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH3 = N3.frac (7334448644446883288679507728609255887062117332255) (51223152526027257060649267116702620246706637847493) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51223152526027257060649267116702620246706637847493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13926206737153630937989242233906655386898086254112070419488301793475150893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (7334448644446883288679507728609255887062117332255 : Int) * (13926206737153630937989242233906655386898086254112070419488301793475150893 : Int) = (5891168380498104911724268071374017452267994184075300902291459412091095 : Int) * 271873284840824958313801 * 51223152526027257060649267116702620246706637847493 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH3) = N3.frac (5891168380498104911724268071374017452267994184075300902291459412091095) (13926206737153630937989242233906655386898086254112070419488301793475150893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13926206737153630937989242233906655386898086254112070419488301793475150893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69631033685768154689946211169533276934490431270560352097441508967375754465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13926206737153630937989242233906655386898086254112070419488301793475150893 + (5891168380498104911724268071374017452267994184075300902291459412091095 : Int) * 5) * (69631033685768154689946211169533276934490431270560352097441508967375754465 : Int) = (13955662579056121462547863574263525474159426225032446923999759090535606368 : Int) * 5 * 13926206737153630937989242233906655386898086254112070419488301793475150893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH3)) = N3.frac (13955662579056121462547863574263525474159426225032446923999759090535606368) (69631033685768154689946211169533276934490431270560352097441508967375754465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69631033685768154689946211169533276934490431270560352097441508967375754465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69631033685768154689946211169533276934490431270560352097441508967375754465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13955662579056121462547863574263525474159426225032446923999759090535606368 : Int) * 69631033685768154689946211169533276934490431270560352097441508967375754465 = (13955662579056121462547863574263525474159426225032446923999759090535606368 : Int) * 69631033685768154689946211169533276934490431270560352097441508967375754465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH3)) = q11EdgeS004G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 2 3 q11EdgeS004G014082P01LogH3 q11EdgeS004G014082P01LogH2 q11EdgeS004G014082P01LogH3_exact hBridge32
theorem q11EdgeS004G014082P01LogH1_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 1 5 = q11EdgeS004G014082P01LogH1 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH1 = N3.frac (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347) (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH2 = N3.frac (13955662579056121462547863574263525474159426225032446923999759090535606368) (69631033685768154689946211169533276934490431270560352097441508967375754465) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69631033685768154689946211169533276934490431270560352097441508967375754465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (13955662579056121462547863574263525474159426225032446923999759090535606368 : Int) * (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) = (11209453102774597574198942702091539774961459508353179343891064629849489516462481115847193060192 : Int) * 271873284840824958313801 * 69631033685768154689946211169533276934490431270560352097441508967375754465 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH2) = N3.frac (11209453102774597574198942702091539774961459508353179343891064629849489516462481115847193060192) (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 + (11209453102774597574198942702091539774961459508353179343891064629849489516462481115847193060192 : Int) * 3) * (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) = (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347 : Int) * 3 * 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH2)) = N3.frac (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347) (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347 : Int) * 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 = (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347 : Int) * 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH2)) = q11EdgeS004G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 1 4 q11EdgeS004G014082P01LogH2 q11EdgeS004G014082P01LogH1 q11EdgeS004G014082P01LogH2_exact hBridge32
theorem q11EdgeS004G014082P01LogH0_exact : hsum (q11EdgeS004G014082P01LogY ^ 2) 0 6 = q11EdgeS004G014082P01LogH0 := by
  have hBridge1 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt2 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge6 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge8 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P01LogH0 = N3.frac (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108) (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P01LogH1 = N3.frac (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347) (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465) := rfl
  have hInt19 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (803218982923613988169 : Int) * (6321482071440082355693718969554675368509336754628197480916736915565007143468728525690319392017347 : Int) * (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) = (5077534399991963490878076692183879544968427132556662841572110696215171645406424134997465903459443851177295205100767643 : Int) * 271873284840824958313801 * 18930817855011923274358560080557751486203125885359532904718537552805472961856798133723416596871465 := rfl
  have hBridge23 : ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH1) = N3.frac (5077534399991963490878076692183879544968427132556662841572110696215171645406424134997465903459443851177295205100767643) (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 + (5077534399991963490878076692183879544968427132556662841572110696215171645406424134997465903459443851177295205100767643 : Int) * 1) * (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) = (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108 : Int) * 1 * 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH1)) = N3.frac (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108) (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108 : Int) * 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 = (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108 : Int) * 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P01LogY ^ 2) * q11EdgeS004G014082P01LogH1)) = q11EdgeS004G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 0 5 q11EdgeS004G014082P01LogH1 q11EdgeS004G014082P01LogH0 q11EdgeS004G014082P01LogH1_exact hBridge32
theorem q11EdgeS004G014082P01LogP0_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P01LogP0 := by
  have hBridge1 : q11EdgeS004G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P01LogP1_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P01LogP1 := by
  have hBridge1 : q11EdgeS004G014082P01LogP1 = N3.frac (803218982923613988169) (271873284840824958313801) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (803218982923613988169 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 1 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP0 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (803218982923613988169 : Int) * 271873284840824958313801 = (803218982923613988169 : Int) * 271873284840824958313801 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP0 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 0 q11EdgeS004G014082P01LogP0 q11EdgeS004G014082P01LogP1 q11EdgeS004G014082P01LogP0_exact hBridge19
theorem q11EdgeS004G014082P01LogP2_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P01LogP2 := by
  have hBridge1 : q11EdgeS004G014082P01LogP2 = N3.frac (645160734528844899529191247057445671972561) (73915083010140342078858971308373189389187067601) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP1 = N3.frac (803218982923613988169) (271873284840824958313801) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73915083010140342078858971308373189389187067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (803218982923613988169 : Int) * (803218982923613988169 : Int) * (73915083010140342078858971308373189389187067601 : Int) = (645160734528844899529191247057445671972561 : Int) * 271873284840824958313801 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP1 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (645160734528844899529191247057445671972561) (73915083010140342078858971308373189389187067601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73915083010140342078858971308373189389187067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73915083010140342078858971308373189389187067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (645160734528844899529191247057445671972561 : Int) * 73915083010140342078858971308373189389187067601 = (645160734528844899529191247057445671972561 : Int) * 73915083010140342078858971308373189389187067601 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP1 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 1 q11EdgeS004G014082P01LogP1 q11EdgeS004G014082P01LogP2 q11EdgeS004G014082P01LogP1_exact hBridge19
theorem q11EdgeS004G014082P01LogP3_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P01LogP3 := by
  have hBridge1 : q11EdgeS004G014082P01LogP3 = N3.frac (518205349010510528863957175567782446291960361289527210346630809) (20095536417249106692625169168696472419766358231041948657270276758261401) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP2 = N3.frac (645160734528844899529191247057445671972561) (73915083010140342078858971308373189389187067601) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (73915083010140342078858971308373189389187067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20095536417249106692625169168696472419766358231041948657270276758261401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645160734528844899529191247057445671972561 : Int) * (803218982923613988169 : Int) * (20095536417249106692625169168696472419766358231041948657270276758261401 : Int) = (518205349010510528863957175567782446291960361289527210346630809 : Int) * 73915083010140342078858971308373189389187067601 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP2 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (518205349010510528863957175567782446291960361289527210346630809) (20095536417249106692625169168696472419766358231041948657270276758261401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20095536417249106692625169168696472419766358231041948657270276758261401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20095536417249106692625169168696472419766358231041948657270276758261401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518205349010510528863957175567782446291960361289527210346630809 : Int) * 20095536417249106692625169168696472419766358231041948657270276758261401 = (518205349010510528863957175567782446291960361289527210346630809 : Int) * 20095536417249106692625169168696472419766358231041948657270276758261401 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP2 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 2 q11EdgeS004G014082P01LogP2 q11EdgeS004G014082P01LogP3 q11EdgeS004G014082P01LogP2_exact hBridge19
theorem q11EdgeS004G014082P01LogP4_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P01LogP4 := by
  have hBridge1 : q11EdgeS004G014082P01LogP4 = N3.frac (416232373377798683384495486513954364273482548386394808207803015975513080412736898721) (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP3 = N3.frac (518205349010510528863957175567782446291960361289527210346630809) (20095536417249106692625169168696472419766358231041948657270276758261401) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (20095536417249106692625169168696472419766358231041948657270276758261401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518205349010510528863957175567782446291960361289527210346630809 : Int) * (803218982923613988169 : Int) * (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 : Int) = (416232373377798683384495486513954364273482548386394808207803015975513080412736898721 : Int) * 20095536417249106692625169168696472419766358231041948657270276758261401 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP3 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (416232373377798683384495486513954364273482548386394808207803015975513080412736898721) (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416232373377798683384495486513954364273482548386394808207803015975513080412736898721 : Int) * 5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 = (416232373377798683384495486513954364273482548386394808207803015975513080412736898721 : Int) * 5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP3 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 3 q11EdgeS004G014082P01LogP3 q11EdgeS004G014082P01LogP4 q11EdgeS004G014082P01LogP3_exact hBridge19
theorem q11EdgeS004G014082P01LogP5_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P01LogP5 := by
  have hBridge1 : q11EdgeS004G014082P01LogP5 = N3.frac (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849) (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP4 = N3.frac (416232373377798683384495486513954364273482548386394808207803015975513080412736898721) (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (416232373377798683384495486513954364273482548386394808207803015975513080412736898721 : Int) * (803218982923613988169 : Int) * (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 : Int) = (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849 : Int) * 5463439496395937452917333356582323661241883372398133594435364373104032600824472765865343895201 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP4 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849) (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849 : Int) * 1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 = (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849 : Int) * 1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP4 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 4 q11EdgeS004G014082P01LogP4 q11EdgeS004G014082P01LogP5 q11EdgeS004G014082P01LogP4_exact hBridge19
theorem q11EdgeS004G014082P01LogP6_exact : (q11EdgeS004G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P01LogP6 := by
  have hBridge1 : q11EdgeS004G014082P01LogP6 = N3.frac (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481) (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801) := rfl
  have hBridge2 : q11EdgeS004G014082P01LogP5 = N3.frac (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849) (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001) := rfl
  have hBridge3 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hInt4 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge8 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge10 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge9.trans hBridge8
  have hInt11 : (1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (334325743604397402249551722984084344425337167367180007224536407376986152267492727870553045634207445231849 : Int) * (803218982923613988169 : Int) * (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 : Int) = (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481 : Int) * 1485363242414265966390318837805164715815977791433878097448789920813805619626516835287660759479839702823248006215969001 * 271873284840824958313801 := rfl
  have hBridge15 : (q11EdgeS004G014082P01LogP5 * (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481) (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481 : Int) * 403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 = (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481 : Int) * 403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 := rfl
  have hBridge19 : (q11EdgeS004G014082P01LogP5 * (q11EdgeS004G014082P01LogY ^ 2)) = q11EdgeS004G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01LogY ^ 2) 5 q11EdgeS004G014082P01LogP5 q11EdgeS004G014082P01LogP6 q11EdgeS004G014082P01LogP5_exact hBridge19
def q11EdgeS004G014082P01LogPositive : QI := ⟨((1404602534673 : Rat) / 1099511627776), ((351150633669 : Rat) / 274877906944)⟩
theorem q11EdgeS004G014082P01LogPositive_exact : logPos q11EdgeS004G014082P01LogArgument q11EdgeS004G014082P01LogK = q11EdgeS004G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P01LogArgument q11EdgeS004G014082P01LogK q11EdgeS004G014082P01LogDown q11EdgeS004G014082P01LogUp q11EdgeS004G014082P01LogY q11EdgeS004G014082P01LogH0 q11EdgeS004G014082P01LogP6 q11EdgeS004G014082P01LogPositive
    q11EdgeS004G014082P01LogDown_exact q11EdgeS004G014082P01LogUp_exact q11EdgeS004G014082P01LogY_exact q11EdgeS004G014082P01LogH0_exact q11EdgeS004G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01LogDown = N3.frac (246536788707) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G014082P01LogUp = N3.frac (986147154829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P01LogY = N3.frac (-28341118237) (521414695651) := rfl
  have hBridge7 : q11EdgeS004G014082P01LogH0 = N3.frac (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108) (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465) := rfl
  have hBridge8 : q11EdgeS004G014082P01LogP6 = N3.frac (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481) (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (246536788707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246536788706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (521414695651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521414695650 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28341118237 : Int) * 1 < (0 : Int) * 521414695651 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28341118236 rfl
  have hBridge16 : q11EdgeS004G014082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082P01LogY) = N3.frac (28341118237) (521414695651) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28341118237) (521414695651))
  have hInt18 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28341118237 : Int) * (5151861169365423537033332849687079619847331474450944270501629186316051643651287258406741997501104014133731636743433356108 : Int) * (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) = (-146009506541594550722644434503157671957326233206345756226584384070513322083719322587757047189132347402599407446973178378786554141596 : Int) * 521414695651 * 5146783634965431573542454772994895740302363047318387607660057075619836472005880834271744531597644570282554341538332588465 := rfl
  have hBridge22 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0) = N3.frac (-146009506541594550722644434503157671957326233206345756226584384070513322083719322587757047189132347402599407446973178378786554141596) (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-146009506541594550722644434503157671957326233206345756226584384070513322083719322587757047189132347402599407446973178378786554141596 : Int) * (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) = (-292019013083189101445288869006315343914652466412691512453168768141026644167438645175514094378264694805198814893946356757573108283192 : Int) * 1 * 2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) = N3.frac (-292019013083189101445288869006315343914652466412691512453168768141026644167438645175514094378264694805198814893946356757573108283192) (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210563200997212088221016359646648904797822051102757207505072516250728537383560167666156009285992753885697738515819873665436471967067949571735970620998451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28341118237 : Int) * (268536783743105025556353474589314028389232337646791429218151346626856411341989952935853505974034165789826300179778697747994481 : Int) * (210563200997212088221016359646648904797822051102757207505072516250728537383560167666156009285992753885697738515819873665436471967067949571735970620998451 : Int) = (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 521414695651 * 403830583896985063115797078864961806373201497809345462408167495591990359522135147374866426319179037238128060955011070379833205793704246482801 := rfl
  have hBridge32 : ((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) = N3.frac (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997) (210563200997212088221016359646648904797822051102757207505072516250728537383560167666156009285992753885697738515819873665436471967067949571735970620998451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (521414695651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28341118237 : Int) * (-28341118237 : Int) * (271873284840824958313801 : Int) = (803218982923613988169 : Int) * 521414695651 * 521414695651 := rfl
  have hBridge37 : (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) = N3.frac (803218982923613988169) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082P01LogY ^ 2) = (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogY) := pow_two q11EdgeS004G014082P01LogY
  have hBridge39 : (q11EdgeS004G014082P01LogY ^ 2) = N3.frac (803218982923613988169) (271873284840824958313801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 271873284840824958313801 - (803218982923613988169 : Int) * 1) * (271873284840824958313801 : Int) = (271070065857901344325632 : Int) * 1 * 271873284840824958313801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2)) = N3.frac (271070065857901344325632) (271873284840824958313801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (210563200997212088221016359646648904797822051102757207505072516250728537383560167666156009285992753885697738515819873665436471967067949571735970620998451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (271873284840824958313801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (209941115748030133320061115258528950176302108795948938037972134623496434552005419482908971140009246245551149673539665539059418101689228603046001410834432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (271070065857901344325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 271873284840824958313801 * (209941115748030133320061115258528950176302108795948938037972134623496434552005419482908971140009246245551149673539665539059418101689228603046001410834432 : Int) = (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 210563200997212088221016359646648904797822051102757207505072516250728537383560167666156009285992753885697738515819873665436471967067949571735970620998451 * (271070065857901344325632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))) = N3.frac (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997) (209941115748030133320061115258528950176302108795948938037972134623496434552005419482908971140009246245551149673539665539059418101689228603046001410834432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (209941115748030133320061115258528950176302108795948938037972134623496434552005419482908971140009246245551149673539665539059418101689228603046001410834432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * (104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 : Int) = (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 1 * 209941115748030133320061115258528950176302108795948938037972134623496434552005419482908971140009246245551149673539665539059418101689228603046001410834432 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2)))) = N3.frac (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997) (104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G014082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((986147154829 : Int) * 274877906944 - (246536788707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (986147154828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (246536788707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (986147154828 : Int) = (1 : Int) * 1099511627776 * (246536788707 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) / q11EdgeS004G014082P01LogDown) = N3.frac (1) (986147154828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-292019013083189101445288869006315343914652466412691512453168768141026644167438645175514094378264694805198814893946356757573108283192 : Int) * 104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 - (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715) * (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) = (-399785924788987256416480699321561083689745726085486110335987753673555175453425559622615212171984444384089382465044541360169435241260208072043940517974023 : Int) * 2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 * 104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) = N3.frac (-399785924788987256416480699321561083689745726085486110335987753673555175453425559622615212171984444384089382465044541360169435241260208072043940517974023) (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-399785924788987256416480699321561083689745726085486110335987753673555175453425559622615212171984444384089382465044541360169435241260208072043940517974023 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560) * (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Int) = (447599154611919446990795739789203477545266471979957016841043879259072040117549207685412210986100711109185646257990483607918428146541156034620456732433810622516847580329 : Int) * 3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogK : Rat) * L2.lo)) = N3.frac (447599154611919446990795739789203477545266471979957016841043879259072040117549207685412210986100711109185646257990483607918428146541156034620456732433810622516847580329) (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-292019013083189101445288869006315343914652466412691512453168768141026644167438645175514094378264694805198814893946356757573108283192 : Int) * 104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 + (7610632739047038962801520529901523895302008338911622239149843781312508673464845099021089489321088144527127665087362429369797215644449997 : Int) * 2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715) * (1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520 : Int) = (-133261974929662241224062988676277895861102877659604479731801343286666144988120289249002689877609170969275043329624808153744293041963384062079615135491411 : Int) * 2683608622607047985824505079388565856206232963033625986144118656353606126229335936683975645171809396402350751068078393764493008265715 * 104970557874015066660030557629264475088151054397974469018986067311748217276002709741454485570004623122775574836769832769529709050844614301523000705417216 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) = N3.frac (-133261974929662241224062988676277895861102877659604479731801343286666144988120289249002689877609170969275043329624808153744293041963384062079615135491411) (1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (986147154828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-133261974929662241224062988676277895861102877659604479731801343286666144988120289249002689877609170969275043329624808153744293041963384062079615135491411 : Int) * 986147154828 + (1 : Int) * 1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520) * (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) = (-399785924785261144271991510721126561632162039353359537229315431699583165866411065428197485182288457688989276523438110430248334876748266837868129090334713 : Int) * 1224656508530175777700356505674752209361762301309702138554837451970395868220031613650302331650053936432381706428981382311179938926520500184435008229867520 * 986147154828 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) / q11EdgeS004G014082P01LogDown)) = N3.frac (-399785924785261144271991510721126561632162039353359537229315431699583165866411065428197485182288457688989276523438110430248334876748266837868129090334713) (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-399785924785261144271991510721126561632162039353359537229315431699583165866411065428197485182288457688989276523438110430248334876748266837868129090334713 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560) * (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Int) = (447599154612274796736721369181027777998813551616166036155127254787582155017980222595751576201308400048947944835442833704479420444961664374315709252155646045138251279191 : Int) * 3673969525590527333101069517024256628085286903929106415664512355911187604660094840950906994950161809297145119286944146933539816779561500553305024689602560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) / q11EdgeS004G014082P01LogDown)) + ((q11EdgeS004G014082P01LogK : Rat) * L2.hi)) = N3.frac (447599154612274796736721369181027777998813551616166036155127254787582155017980222595751576201308400048947944835442833704479420444961664374315709252155646045138251279191) (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1404602534673 : Int) * 350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 ≤ (447599154611919446990795739789203477545266471979957016841043879259072040117549207685412210986100711109185646257990483607918428146541156034620456732433810622516847580329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329490345603319880078441996630125374995433743212976276773655462294854553735494707699418671451233815877921023609852399630565462941289407392339625054018961031625707618304 rfl
  have hInt115 : (447599154611919446990795739789203477545266471979957016841043879259072040117549207685412210986100711109185646257990483607918428146541156034620456732433810622516847580329 : Int) * 1099511627776 < ((1404602534673 : Int)+1) * 350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20886691978174196946119839328761403653446920079823331043471036491231300285586724733796183261267882549007031131715607546171351250487011346340740001981038968374292381695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogK : Rat) * L2.lo))) = N3.frac (1404602534673) 1099511627776 := root129_rdn_cert (1404602534673 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1404602534676 : Int)-1) * 350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 < (447599154612274796736721369181027777998813551616166036155127254787582155017980222595751576201308400048947944835442833704479420444961664374315709252155646045138251279191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19447448012808522471363822584396421556953152427812289872243194976380213756293983176547578095346938434027579873123806979224512877446823653699703198855434945410646409215 rfl
  have hInt119 : (447599154612274796736721369181027777998813551616166036155127254787582155017980222595751576201308400048947944835442833704479420444961664374315709252155646045138251279191 : Int) * 1099511627776 ≤ (1404602534676 : Int) * 350377037581494077024561835958886778648880663292799607817126498786085854021081432433214854712501698426928054741568007176736814191776418738680365056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330929589568685554553198013374490357091927510864987317944883303809705640264787449256667276617154759992900474868444200197512301314329595084980661857144565054589353590784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) / q11EdgeS004G014082P01LogDown)) + ((q11EdgeS004G014082P01LogK : Rat) * L2.hi))) = N3.frac (1404602534676) 1099511627776 := root129_rup_cert (1404602534676 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082P01LogPositive.lo = N3.frac (1404602534673) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G014082P01LogPositive.hi = N3.frac (351150633669) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1404602534673 : Int) * 1099511627776 = (1404602534673 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogK : Rat) * L2.lo))) = q11EdgeS004G014082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1404602534676 : Int) * 274877906944 = (351150633669 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082P01LogY * q11EdgeS004G014082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P01LogY) * q11EdgeS004G014082P01LogP6) / ((1 : Rat) - (q11EdgeS004G014082P01LogY ^ 2))))) + ((q11EdgeS004G014082P01LogUp - q11EdgeS004G014082P01LogDown) / q11EdgeS004G014082P01LogDown)) + ((q11EdgeS004G014082P01LogK : Rat) * L2.hi))) = q11EdgeS004G014082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082P01LogValue : QI := ⟨((1404602534673 : Rat) / 1099511627776), ((351150633669 : Rat) / 274877906944)⟩
theorem q11EdgeS004G014082P01LogValue_exact : logI q11EdgeS004G014082P01LogArgument = q11EdgeS004G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P01LogArgument q11EdgeS004G014082P01LogK q11EdgeS004G014082P01LogPositive q11EdgeS004G014082P01LogValue q11EdgeS004G014082P01LogK_exact q11EdgeS004G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01LogArgument = N3.frac (28163151224081206783879472864533897701621889) (7850175324768840498039548798926698006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7850175324768840498039548798926698006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7850175324768840498039548798926698006249999 rfl
  have hInt7 : (0 : Int) * 7850175324768840498039548798926698006250000 < (28163151224081206783879472864533897701621889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28163151224081206783879472864533897701621888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P01LogPositive.lo = N3.frac (1404602534673) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082P01LogPositive.hi = N3.frac (351150633669) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G014082P01LogValue.lo = N3.frac (1404602534673) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082P01LogValue.hi = N3.frac (351150633669) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1404602534673 : Int) * 1099511627776 = (1404602534673 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082P01LogPositive.lo = q11EdgeS004G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351150633669 : Int) * 274877906944 = (351150633669 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G014082P01LogPositive.hi = q11EdgeS004G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P01AtanMagnitude : Rat := ((4919986009337788827583 : Rat) / 1989193025325000000000)
def q11EdgeS004G014082P01AtanReduced : Rat := ((1989193025325000000000 : Rat) / 4919986009337788827583)
def q11EdgeS004G014082P01AtanRatio : Rat := ((-941599958687788827583 : Rat) / 11829165044000577655166)
def q11EdgeS004G014082P01AtanDown : Rat := ((-43760489411 : Rat) / 549755813888)
def q11EdgeS004G014082P01AtanUp : Rat := ((-87520978821 : Rat) / 1099511627776)
def q11EdgeS004G014082P01AtanIndex : Nat := 2
theorem q11EdgeS004G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P01AtanArgument = q11EdgeS004G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P01AtanArgument = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt5 : (0 : Int) * 1989193025325000000000 ≤ (4919986009337788827583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4919986009337788827583 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P01AtanMagnitude = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hInt8 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4919986009337788827583 : Int) * 1989193025325000000000 = (4919986009337788827583 : Int) * 1989193025325000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P01AtanArgument = q11EdgeS004G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P01AtanMagnitude = q11EdgeS004G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P01AtanMagnitude = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt5 : (1 : Int) * 1989193025325000000000 < (4919986009337788827583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2930792984012788827582 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1989193025325000000000 * (4919986009337788827583 : Int) = (1989193025325000000000 : Int) * 1 * (4919986009337788827583 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P01AtanMagnitude) = N3.frac (1989193025325000000000) (4919986009337788827583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P01AtanReduced = N3.frac (1989193025325000000000) (4919986009337788827583) := rfl
  have hInt14 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1989193025325000000000 : Int) * 4919986009337788827583 = (1989193025325000000000 : Int) * 4919986009337788827583 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P01AtanMagnitude) = q11EdgeS004G014082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P01AtanIndex_exact : atIdx q11EdgeS004G014082P01AtanReduced = q11EdgeS004G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P01AtanReduced = N3.frac (1989193025325000000000) (4919986009337788827583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4919986009337788827583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4919986009337788827582 rfl
  have hInt12 : (1 : Int) * 4919986009337788827583 ≤ (1989193025325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10993558193262211172417 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4919986009337788827583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4919986009337788827582 rfl
  have hInt24 : (3 : Int) * 4919986009337788827583 ≤ (1989193025325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153586174586633517251 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4919986009337788827583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4919986009337788827582 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1989193025325000000000 : Int) * 8 < (5 : Int) * 4919986009337788827583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8686385844088944137914 rfl
  have hBridge37 : q11EdgeS004G014082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P01AtanIndex]
theorem q11EdgeS004G014082P01AtanRatio_exact : (q11EdgeS004G014082P01AtanReduced - (q11EdgeS004G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P01AtanReduced * ((q11EdgeS004G014082P01AtanIndex : Rat) / 4)) = q11EdgeS004G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P01AtanReduced = N3.frac (1989193025325000000000) (4919986009337788827583) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9839972018675577655166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1989193025325000000000 : Int) * 2 - (1 : Int) * 4919986009337788827583) * (9839972018675577655166 : Int) = (-941599958687788827583 : Int) * 4919986009337788827583 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P01AtanReduced - ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-941599958687788827583) (9839972018675577655166) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1989193025325000000000 : Int) * (1 : Int) * (4919986009337788827583 : Int) = (994596512662500000000 : Int) * 4919986009337788827583 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P01AtanReduced * ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (4919986009337788827583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4919986009337788827583 + (994596512662500000000 : Int) * 1) * (4919986009337788827583 : Int) = (5914582522000288827583 : Int) * 1 * 4919986009337788827583 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P01AtanReduced * ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5914582522000288827583) (4919986009337788827583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9839972018675577655166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4919986009337788827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11829165044000577655166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5914582522000288827583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-941599958687788827583 : Int) * 4919986009337788827583 * (11829165044000577655166 : Int) = (-941599958687788827583 : Int) * 9839972018675577655166 * (5914582522000288827583 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P01AtanReduced - ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P01AtanReduced * ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-941599958687788827583) (11829165044000577655166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P01AtanRatio = N3.frac (-941599958687788827583) (11829165044000577655166) := rfl
  have hInt35 : (11829165044000577655166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11829165044000577655166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-941599958687788827583 : Int) * 11829165044000577655166 = (-941599958687788827583 : Int) * 11829165044000577655166 := rfl
  have hBridge38 : ((q11EdgeS004G014082P01AtanReduced - ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P01AtanReduced * ((q11EdgeS004G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P01AtanDown_exact : rdn q11EdgeS004G014082P01AtanRatio = q11EdgeS004G014082P01AtanDown := by
  have hBridge1 : q11EdgeS004G014082P01AtanRatio = N3.frac (-941599958687788827583) (11829165044000577655166) := rfl
  have hInt2 : 0 < (11829165044000577655166 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87520978822 : Int) * 11829165044000577655166 ≤ (-941599958687788827583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7292208323618967149044 rfl
  have hInt4 : (-941599958687788827583 : Int) * 1099511627776 < ((-87520978822 : Int)+1) * 11829165044000577655166 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4536956720381610506121 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P01AtanRatio) = N3.frac (-87520978822) 1099511627776 := root129_rdn_cert (-87520978822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87520978822 : Int) * 549755813888 = (-43760489411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P01AtanRatio) = q11EdgeS004G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P01AtanUp_exact : rup q11EdgeS004G014082P01AtanRatio = q11EdgeS004G014082P01AtanUp := by
  have hBridge1 : q11EdgeS004G014082P01AtanRatio = N3.frac (-941599958687788827583) (11829165044000577655166) := rfl
  have hInt2 : 0 < (11829165044000577655166 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87520978821 : Int)-1) * 11829165044000577655166 < (-941599958687788827583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7292208323618967149043 rfl
  have hInt4 : (-941599958687788827583 : Int) * 1099511627776 ≤ (-87520978821 : Int) * 11829165044000577655166 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4536956720381610506122 rfl
  have hBridge5 : (rup q11EdgeS004G014082P01AtanRatio) = N3.frac (-87520978821) 1099511627776 := root129_rup_cert (-87520978821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P01AtanUp = N3.frac (-87520978821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87520978821 : Int) * 1099511627776 = (-87520978821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P01AtanRatio) = q11EdgeS004G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P01AtanH0 : Rat := ((8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G014082P01AtanH1 : Rat := ((9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G014082P01AtanH2 : Rat := ((19045479131008105301334807894721463139084802452412536598786037876919253117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G014082P01AtanH3 : Rat := ((8998707327604296763242919838817399960262850485999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G014082P01AtanH4 : Rat := ((3307311180038818042299695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P01AtanP1 : Rat := ((1914980433490243126921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082P01AtanP2 : Rat := ((3667150060650479480173239397079279714940241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082P01AtanP3 : Rat := ((7022520612818226569221590755249613508654434121295062268493327961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082P01AtanP4 : Rat := ((13447989567328815329915250884913736608685074023327064742536803756950359872026201138081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082P01AtanP5 : Rat := ((25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082P01AtanP6 : Rat := ((49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082P01AtanH6_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 6 0 = q11EdgeS004G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P01AtanH5_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 5 1 = q11EdgeS004G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1914980433490243126921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH6)) = q11EdgeS004G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 5 0 q11EdgeS004G014082P01AtanH6 q11EdgeS004G014082P01AtanH5 q11EdgeS004G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91edc5048f8f9759 : q11EdgeS004G014082P01AtanH4 = N3.frac (3307311180038818042299695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanH4_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 4 2 = q11EdgeS004G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH4 = N3.frac (3307311180038818042299695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91edc5048f8f9759
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1914980433490243126921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1914980433490243126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH5) = N3.frac (-1914980433490243126921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1914980433490243126921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307311180038818042299695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH5)) = N3.frac (3307311180038818042299695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307311180038818042299695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307311180038818042299695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH5)) = q11EdgeS004G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 4 1 q11EdgeS004G014082P01AtanH5 q11EdgeS004G014082P01AtanH4 q11EdgeS004G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25dda97fa80faef1 : q11EdgeS004G014082P01AtanH3 = N3.frac (8998707327604296763242919838817399960262850485999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanH3_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 3 3 = q11EdgeS004G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH3 = N3.frac (8998707327604296763242919838817399960262850485999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25dda97fa80faef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH4 = N3.frac (3307311180038818042299695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91edc5048f8f9759
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1914980433490243126921 : Int) * (3307311180038818042299695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6333436197237863306054294802085889122604589095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH4) = N3.frac (-6333436197237863306054294802085889122604589095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6333436197237863306054294802085889122604589095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998707327604296763242919838817399960262850485999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH4)) = N3.frac (8998707327604296763242919838817399960262850485999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998707327604296763242919838817399960262850485999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998707327604296763242919838817399960262850485999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH4)) = q11EdgeS004G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 3 2 q11EdgeS004G014082P01AtanH4 q11EdgeS004G014082P01AtanH3 q11EdgeS004G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b46e8f714fc67aeb : q11EdgeS004G014082P01AtanH2 = N3.frac (19045479131008105301334807894721463139084802452412536598786037876919253117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanH2_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 2 4 = q11EdgeS004G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH2 = N3.frac (19045479131008105301334807894721463139084802452412536598786037876919253117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b46e8f714fc67aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH3 = N3.frac (8998707327604296763242919838817399960262850485999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25dda97fa80faef1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1914980433490243126921 : Int) * (8998707327604296763242919838817399960262850485999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17232348459067503486867071102090283021934323688754986424895854290479079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH3) = N3.frac (-17232348459067503486867071102090283021934323688754986424895854290479079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17232348459067503486867071102090283021934323688754986424895854290479079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19045479131008105301334807894721463139084802452412536598786037876919253117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH3)) = N3.frac (19045479131008105301334807894721463139084802452412536598786037876919253117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19045479131008105301334807894721463139084802452412536598786037876919253117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19045479131008105301334807894721463139084802452412536598786037876919253117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH3)) = q11EdgeS004G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 2 3 q11EdgeS004G014082P01AtanH3 q11EdgeS004G014082P01AtanH2 q11EdgeS004G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44dc20b3b729e58f : q11EdgeS004G014082P01AtanH1 = N3.frac (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanH1_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 1 5 = q11EdgeS004G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH1 = N3.frac (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44dc20b3b729e58f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH2 = N3.frac (19045479131008105301334807894721463139084802452412536598786037876919253117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b46e8f714fc67aeb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1914980433490243126921 : Int) * (19045479131008105301334807894721463139084802452412536598786037876919253117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-36471719882327280459353789254127539073925241283677595115031925330347453261446498443305955862757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH2) = N3.frac (-36471719882327280459353789254127539073925241283677595115031925330347453261446498443305955862757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-36471719882327280459353789254127539073925241283677595115031925330347453261446498443305955862757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH2)) = N3.frac (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH2)) = q11EdgeS004G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 1 4 q11EdgeS004G014082P01AtanH2 q11EdgeS004G014082P01AtanH1 q11EdgeS004G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd904631755549a9 : q11EdgeS004G014082P01AtanH0 = N3.frac (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanH0_exact : hsum (-q11EdgeS004G014082P01AtanDown ^ 2) 0 6 = q11EdgeS004G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge8 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (-1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P01AtanH0 = N3.frac (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd904631755549a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P01AtanH1 = N3.frac (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44dc20b3b729e58f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1914980433490243126921 : Int) * (9600501039838966255346310549128031415481245552942626894294472203711307950162927858105605022308123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18384771642994353499714433151642842789801133223452043622099892671740297692712095320917474649916816843530155180258279283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH1) = N3.frac (-18384771642994353499714433151642842789801133223452043622099892671740297692712095320917474649916816843530155180258279283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18384771642994353499714433151642842789801133223452043622099892671740297692712095320917474649916816843530155180258279283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH1)) = N3.frac (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P01AtanDown ^ 2)) * q11EdgeS004G014082P01AtanH1)) = q11EdgeS004G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P01AtanDown ^ 2) 0 5 q11EdgeS004G014082P01AtanH1 q11EdgeS004G014082P01AtanH0 q11EdgeS004G014082P01AtanH1_exact hBridge33
theorem q11EdgeS004G014082P01AtanP0_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c230e14eefc6eb4 : q11EdgeS004G014082P01AtanP1 = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP1_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP1 = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c230e14eefc6eb4
  have hBridge2 : q11EdgeS004G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP0 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1914980433490243126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1914980433490243126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP0 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 0 q11EdgeS004G014082P01AtanP0 q11EdgeS004G014082P01AtanP1 q11EdgeS004G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bdcbfe58a6e4ddf : q11EdgeS004G014082P01AtanP2 = N3.frac (3667150060650479480173239397079279714940241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP2_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP2 = N3.frac (3667150060650479480173239397079279714940241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4bdcbfe58a6e4ddf
  have hBridge2 : q11EdgeS004G014082P01AtanP1 = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c230e14eefc6eb4
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1914980433490243126921 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3667150060650479480173239397079279714940241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP1 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (3667150060650479480173239397079279714940241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3667150060650479480173239397079279714940241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3667150060650479480173239397079279714940241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP1 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 1 q11EdgeS004G014082P01AtanP1 q11EdgeS004G014082P01AtanP2 q11EdgeS004G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3933ce5fced1734 : q11EdgeS004G014082P01AtanP3 = N3.frac (7022520612818226569221590755249613508654434121295062268493327961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP3_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP3 = N3.frac (7022520612818226569221590755249613508654434121295062268493327961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3933ce5fced1734
  have hBridge2 : q11EdgeS004G014082P01AtanP2 = N3.frac (3667150060650479480173239397079279714940241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4bdcbfe58a6e4ddf
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3667150060650479480173239397079279714940241 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7022520612818226569221590755249613508654434121295062268493327961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP2 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (7022520612818226569221590755249613508654434121295062268493327961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7022520612818226569221590755249613508654434121295062268493327961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7022520612818226569221590755249613508654434121295062268493327961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP2 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 2 q11EdgeS004G014082P01AtanP2 q11EdgeS004G014082P01AtanP3 q11EdgeS004G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_89d3f53ce0a7d78f : q11EdgeS004G014082P01AtanP4 = N3.frac (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP4_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP4 = N3.frac (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89d3f53ce0a7d78f
  have hBridge2 : q11EdgeS004G014082P01AtanP3 = N3.frac (7022520612818226569221590755249613508654434121295062268493327961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3933ce5fced1734
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7022520612818226569221590755249613508654434121295062268493327961 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP3 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP3 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 3 q11EdgeS004G014082P01AtanP3 q11EdgeS004G014082P01AtanP4 q11EdgeS004G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_129b3efd28f87ee2 : q11EdgeS004G014082P01AtanP5 = N3.frac (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP5_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP5 = N3.frac (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_129b3efd28f87ee2
  have hBridge2 : q11EdgeS004G014082P01AtanP4 = N3.frac (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89d3f53ce0a7d78f
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13447989567328815329915250884913736608685074023327064742536803756950359872026201138081 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP4 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP4 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 4 q11EdgeS004G014082P01AtanP4 q11EdgeS004G014082P01AtanP5 q11EdgeS004G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5689a9f963b6abb9 : q11EdgeS004G014082P01AtanP6 = N3.frac (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanP6_exact : (q11EdgeS004G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P01AtanP6 = N3.frac (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5689a9f963b6abb9
  have hBridge2 : q11EdgeS004G014082P01AtanP5 = N3.frac (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_129b3efd28f87ee2
  have hBridge3 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43760489411 : Int) * (-43760489411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1914980433490243126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P01AtanDown ^ 2) = (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanDown) := pow_two q11EdgeS004G014082P01AtanDown
  have hBridge10 : (q11EdgeS004G014082P01AtanDown ^ 2) = N3.frac (1914980433490243126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25752636891215601890146409281619953326294017154215875396618372292190681378970844153385812411046718329378601 : Int) * (1914980433490243126921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P01AtanP5 * (q11EdgeS004G014082P01AtanDown ^ 2)) = N3.frac (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P01AtanP5 * (q11EdgeS004G014082P01AtanDown ^ 2)) = q11EdgeS004G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P01AtanDown ^ 2) 5 q11EdgeS004G014082P01AtanP5 q11EdgeS004G014082P01AtanP6 q11EdgeS004G014082P01AtanP5_exact hBridge19
def q11EdgeS004G014082P01AtanSeries : QI := ⟨((-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099 : Rat) / (45045 * 2 ^ 507)), ((-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G014082P01AtanShifted : QI := ⟨((691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G014082P01AtanPositive : QI := ⟨((427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G014082P01AtanValue : QI := ⟨((1304659718927 : Rat) / 1099511627776), ((1304659718929 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_066bacc381dc4226 : q11EdgeS004G014082P01AtanSeries.lo = N3.frac (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_668117e547c1318b : q11EdgeS004G014082P01AtanSeries.hi = N3.frac (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanSeries_exact : atser q11EdgeS004G014082P01AtanRatio = q11EdgeS004G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P01AtanRatio q11EdgeS004G014082P01AtanDown q11EdgeS004G014082P01AtanUp q11EdgeS004G014082P01AtanH0 q11EdgeS004G014082P01AtanP6 q11EdgeS004G014082P01AtanSeries
    q11EdgeS004G014082P01AtanDown_exact q11EdgeS004G014082P01AtanUp_exact q11EdgeS004G014082P01AtanH0_exact q11EdgeS004G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01AtanDown = N3.frac (-43760489411) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P01AtanUp = N3.frac (-87520978821) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P01AtanH0 = N3.frac (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd904631755549a9
  have hBridge7 : q11EdgeS004G014082P01AtanP6 = N3.frac (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5689a9f963b6abb9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43760489411 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43760489410 rfl
  have hBridge11 : q11EdgeS004G014082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-43760489411 : Int) * (8719404122469445356615285499456204954624681847394965409462113652653790962354509329866310210033362075661747667950181236877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-381565391771553910699206319899695103175099125462171301735478103702634751457122005157715373991806127068724889641087850091886841209447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) = N3.frac (-381565391771553910699206319899695103175099125462171301735478103702634751457122005157715373991806127068724889641087850091886841209447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P01AtanDown) = N3.frac (43760489411) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43760489411) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43760489411 : Int) * (49315795757456880439958826466918250786947930466318198820787501940152015447507490139630556317609850275331943320324323573104417521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) = N3.frac (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat)) = N3.frac (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-381565391771553910699206319899695103175099125462171301735478103702634751457122005157715373991806127068724889641087850091886841209447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) - (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat))) = N3.frac (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-381565391771553910699206319899695103175099125462171301735478103702634751457122005157715373991806127068724889641087850091886841209447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2158083358039230540781911246881562655364877328179681831653664165333164227720959948598489871188805005802958940179104742806573547325043370131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1499173825448001928507123620123872958377049020418891429323674993224402782765562380741962591807527070727173334324912401885180995535981119068650289624998941269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) + (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat))) = N3.frac (-1499173825448001928507123620123872958377049020418891429323674993224402782765562380741962591807527070727173334324912401885180995535981119068650289624998941269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-87520978821 : Int) * 549755813888 - (-43760489411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G014082P01AtanUp - q11EdgeS004G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1499173825448001928507123620123872958377049020418891429323674993224402782765562380741962591807527070727173334324912401885180995535981119068650289624998941269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) + (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P01AtanUp - q11EdgeS004G014082P01AtanDown)) = N3.frac (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P01AtanSeries.lo = N3.frac (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_066bacc381dc4226
  have hBridge53 : q11EdgeS004G014082P01AtanSeries.hi = N3.frac (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_668117e547c1318b
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) - (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat))) = q11EdgeS004G014082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P01AtanDown * q11EdgeS004G014082P01AtanH0) + (((-q11EdgeS004G014082P01AtanDown) * q11EdgeS004G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P01AtanUp - q11EdgeS004G014082P01AtanDown)) = q11EdgeS004G014082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d1e9fb2238e51ab2 : q11EdgeS004G014082P01AtanShifted.lo = N3.frac (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2773d6b01b0df883 : q11EdgeS004G014082P01AtanShifted.hi = N3.frac (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanShifted_exact : atanS q11EdgeS004G014082P01AtanReduced = q11EdgeS004G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P01AtanReduced q11EdgeS004G014082P01AtanRatio q11EdgeS004G014082P01AtanIndex q11EdgeS004G014082P01AtanSeries q11EdgeS004G014082P01AtanShifted
    q11EdgeS004G014082P01AtanIndex_exact q11EdgeS004G014082P01AtanRatio_exact q11EdgeS004G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P01AtanSeries.lo = N3.frac (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_066bacc381dc4226
  have hBridge9 : q11EdgeS004G014082P01AtanSeries.hi = N3.frac (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_668117e547c1318b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1499173825448016884024794831991520577021989909648093107923559278419496142658228139570060698059970858261980672743602616390636436731848768623333252175553949099 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P01AtanSeries.lo) = N3.frac (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1499173825430836503281417581297873929175873095584608518760156484253400496968891864387575831265740060422913691277928221695683466076957015789295609350142759509 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P01AtanSeries.hi) = N3.frac (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P01AtanShifted.lo = N3.frac (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1e9fb2238e51ab2
  have hBridge21 : q11EdgeS004G014082P01AtanShifted.hi = N3.frac (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2773d6b01b0df883
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P01AtanSeries.lo) = q11EdgeS004G014082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P01AtanSeries.hi) = q11EdgeS004G014082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f803e2ca8e58f6a4 : q11EdgeS004G014082P01AtanPositive.lo = N3.frac (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad6752e585a038ce : q11EdgeS004G014082P01AtanPositive.hi = N3.frac (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P01AtanPositive_exact : atanP q11EdgeS004G014082P01AtanMagnitude = q11EdgeS004G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P01AtanMagnitude q11EdgeS004G014082P01AtanReduced q11EdgeS004G014082P01AtanShifted q11EdgeS004G014082P01AtanPositive
    q11EdgeS004G014082P01AtanReduced_exact q11EdgeS004G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01AtanMagnitude = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt7 : (1 : Int) * 1989193025325000000000 < (4919986009337788827583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2930792984012788827582 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P01AtanShifted.lo = N3.frac (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1e9fb2238e51ab2
  have hBridge24 : q11EdgeS004G014082P01AtanShifted.hi = N3.frac (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2773d6b01b0df883
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (138311740153968280284891821858786740097285606284818088422095916139128355018751573462701213574073911082906147569036734216411487049146711978920519580526469755023687750679743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P01AtanShifted.hi) = N3.frac (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (691558700768202952636555243925564606897163727960167437268552298342289332645146850351359420303365445631297977908545468429308634294465642872940863577746675847848392567787589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P01AtanShifted.lo) = N3.frac (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P01AtanPositive.lo = N3.frac (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f803e2ca8e58f6a4
  have hBridge46 : q11EdgeS004G014082P01AtanPositive.hi = N3.frac (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6752e585a038ce
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P01AtanShifted.hi) = q11EdgeS004G014082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P01AtanShifted.lo) = q11EdgeS004G014082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P01AtanValue_exact : atanI q11EdgeS004G014082P01AtanArgument = q11EdgeS004G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P01AtanArgument q11EdgeS004G014082P01AtanMagnitude q11EdgeS004G014082P01AtanPositive q11EdgeS004G014082P01AtanValue
    q11EdgeS004G014082P01AtanMagnitude_exact q11EdgeS004G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01AtanArgument = N3.frac (4919986009337788827583) (1989193025325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt7 : (0 : Int) * 1989193025325000000000 ≤ (4919986009337788827583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4919986009337788827583 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P01AtanPositive.lo = N3.frac (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f803e2ca8e58f6a4
  have hBridge10 : q11EdgeS004G014082P01AtanPositive.hi = N3.frac (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6752e585a038ce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1304659718927 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272372798281136130578539683140814926467213412259779399796908221417031229607271464297528390042174128167226149980809470674108568774324850243074093041053113553964986875772928 rfl
  have hInt13 : (427151467327977445544526357532458339417593124524066837307586269570652337222085869227938580070942869959249048378176476096338249656413153631604474852545184154729362047468353 : Int) * 1099511627776 < ((1304659718927 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87612260148262576781675477732230004713447332281260281458645635213560437529077572139768732293813061185463524546841758326404593630727414234677819862422086446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P01AtanPositive.lo) = N3.frac (1304659718927) 1099511627776 := root129_rdn_cert (1304659718927 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1304659718929 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1363432202969674245488144633604041724169465122175149205103841980547411711259628547195952453746535451929838250903060618220917895427583407215221125108909616577758799956279295 rfl
  have hInt17 : (2135757336641525676519535279491395758361235305106083314659375148820140120590429209517604339600127185490410429885920262868257291096524965904696937647737900312860654245539771 : Int) * 1099511627776 ≤ (1304659718929 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 436493089177319291312931170761182931733838600530049201173927302605546624422116634990533157933400494833610121735195526781647916597677915173538439408466383422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G014082P01AtanPositive.hi) = N3.frac (1304659718929) 1099511627776 := root129_rup_cert (1304659718929 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P01AtanValue.lo = N3.frac (1304659718927) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G014082P01AtanValue.hi = N3.frac (1304659718929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1304659718927 : Int) * 1099511627776 = (1304659718927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P01AtanPositive.lo) = q11EdgeS004G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1304659718929 : Int) * 1099511627776 = (1304659718929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P01AtanPositive.hi) = q11EdgeS004G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P01 : EV := ⟨⟨((228762523345 : Rat) / 1099511627776), ((114381261675 : Rat) / 549755813888)⟩, ⟨((1404602534673 : Rat) / 2199023255552), ((351150633669 : Rat) / 549755813888)⟩, ⟨((1304659718927 : Rat) / 1099511627776), ((1304659718929 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G014082P01AtU_exact : edge q11EdgeS004G014082P01U q11EdgeS004G014082Y = q11EdgeS004G014082P01 := by
  refine q11Edge082_exact q11EdgeS004G014082P01U q11EdgeS004G014082Y q11EdgeS004G014082P01LogArgument q11EdgeS004G014082P01AtanArgument q11EdgeS004G014082P01LogValue q11EdgeS004G014082P01AtanValue q11EdgeS004G014082P01
    q11EdgeS004G014082P01LogArgument_exact q11EdgeS004G014082P01AtanArgument_exact q11EdgeS004G014082P01LogValue_exact q11EdgeS004G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P01U = N3.frac (4919986009337788827583) (2801816433096365522500) := rfl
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
  have hInt17 : 0 < (2801816433096365522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2801816433096365522499 rfl
  have hInt18 : (0 : Int) * 2801816433096365522500 ≤ (4919986009337788827583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4919986009337788827583 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P01LogValue.lo = N3.frac (1404602534673) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082P01LogValue.hi = N3.frac (351150633669) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1404602534673 : Int) * (2199023255552 : Int) = (1404602534673 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) = N3.frac (1404602534673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (351150633669 : Int) * (549755813888 : Int) = (351150633669 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) = N3.frac (351150633669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P01AtanValue.lo = N3.frac (1304659718927) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G014082P01AtanValue.hi = N3.frac (1304659718929) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1404602534673 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-794420720879 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-794420720879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4919986009337788827583 : Int) * (-794420720879 : Int) * (6161259494166662111026919505920000 : Int) = (-3908538832252720625824359099205457 : Int) * 2801816433096365522500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3908538832252720625824359099205457) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (1304659718927 : Int) * (9626967959635409548479561728 : Int) = (8110062541600197790082109375 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.lo) = N3.frac (8110062541600197790082109375) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (473943038012820162386686115840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3908538832252720625824359099205457 : Int) * 9626967959635409548479561728 + (8110062541600197790082109375 : Int) * 6161259494166662111026919505920000) * (473943038012820162386686115840000 : Int) = (98607784182415843063706992368811 : Int) * 6161259494166662111026919505920000 * 9626967959635409548479561728 := rfl
  have hBridge57 : ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.lo)) = N3.frac (98607784182415843063706992368811) (473943038012820162386686115840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((351150633669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-198605180219 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-198605180219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4919986009337788827583 : Int) * (-198605180219 : Int) * (1540314873541665527756729876480000 : Int) = (-977134708059490166949086433180677 : Int) * 2801816433096365522500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-977134708059490166949086433180677) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (1304659718929 : Int) * (9626967959635409548479561728 : Int) = (8110062541612630246490390625 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.hi) = N3.frac (8110062541612630246490390625) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-977134708059490166949086433180677 : Int) * 9626967959635409548479561728 + (8110062541612630246490390625 : Int) * 1540314873541665527756729876480000) * (1540314873541665527756729876480000 : Int) = (320475298598530672489376066819323 : Int) * 1540314873541665527756729876480000 * 9626967959635409548479561728 := rfl
  have hBridge77 : ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.hi)) = N3.frac (320475298598530672489376066819323) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (473943038012820162386686115840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (228762523345 : Int) * 473943038012820162386686115840000 ≤ (98607784182415843063706992368811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184554115836860556109218458894336 rfl
  have hInt80 : (98607784182415843063706992368811 : Int) * 1099511627776 < ((228762523345 : Int)+1) * 473943038012820162386686115840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289388922175959606277467656945663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.lo))) = N3.frac (228762523345) 1099511627776 := root129_rdn_cert (228762523345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1540314873541665527756729876480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((228762523350 : Int)-1) * 1540314873541665527756729876480000 < (320475298598530672489376066819323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682868612860495334988488688795647 rfl
  have hInt84 : (320475298598530672489376066819323 : Int) * 1099511627776 ≤ (228762523350 : Int) * 1540314873541665527756729876480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 857446260681170192768241187684352 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.hi))) = N3.frac (228762523350) 1099511627776 := root129_rup_cert (228762523350 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P01.g.lo = N3.frac (228762523345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (228762523345 : Int) * 1099511627776 = (228762523345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.lo))) = q11EdgeS004G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P01.g.hi = N3.frac (114381261675) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (228762523350 : Int) * 549755813888 = (114381261675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P01AtanValue.hi))) = q11EdgeS004G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P01.l.lo = N3.frac (1404602534673) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1404602534673 : Int) * 2199023255552 = (1404602534673 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.lo) = q11EdgeS004G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P01.l.hi = N3.frac (351150633669) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (351150633669 : Int) * 549755813888 = (351150633669 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P01LogValue.hi) = q11EdgeS004G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P01.a.lo = N3.frac (1304659718927) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1304659718927 : Int) * 1099511627776 = (1304659718927 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G014082P01AtanValue.lo = q11EdgeS004G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P01.a.hi = N3.frac (1304659718929) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1304659718929 : Int) * 1099511627776 = (1304659718929 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G014082P01AtanValue.hi = q11EdgeS004G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P01_exact : edge (q11EdgeS004G014082X - pinnedEdge 1) q11EdgeS004G014082Y = q11EdgeS004G014082P01 := by
  rw [q11EdgeS004G014082P01U_exact]
  exact q11EdgeS004G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
