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
def q11EdgeS004G014082E0U : Rat := ((11941334343497851797041 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082E0LogArgument : Rat := ((158423021471207775538130274569942953056355681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082E0AtanArgument : Rat := ((11941334343497851797041 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082E0U_exact : q11EdgeS004G014082X = q11EdgeS004G014082E0U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082E0U = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11941334343497851797041 : Int) * 5603632866192731045000 = (11941334343497851797041 : Int) * 5603632866192731045000 := rfl
  have hBridge6 : q11EdgeS004G014082X = q11EdgeS004G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G014082E0LogArgument_exact : q11EdgeS004G014082E0U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082E0LogArgument := by
  have hBridge1 : q11EdgeS004G014082E0U = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11941334343497851797041 : Int) * (11941334343497851797041 : Int) * (31400701299075361992158195195706792025000000 : Int) = (142595465903201271172707774569942953056355681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082E0U * q11EdgeS004G014082E0U) = N3.frac (142595465903201271172707774569942953056355681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0U ^ 2) = (q11EdgeS004G014082E0U * q11EdgeS004G014082E0U) := pow_two q11EdgeS004G014082E0U
  have hBridge8 : (q11EdgeS004G014082E0U ^ 2) = N3.frac (142595465903201271172707774569942953056355681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((142595465903201271172707774569942953056355681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082E0U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082E0LogArgument = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 = (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082E0U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082E0AtanArgument_exact : q11EdgeS004G014082E0U / q11EdgeS004G014082Y = q11EdgeS004G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G014082E0U = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11941334343497851797041 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (11941334343497851797041 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082E0U / q11EdgeS004G014082Y) = N3.frac (11941334343497851797041) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082E0AtanArgument = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11941334343497851797041 : Int) * 3978386050650000000000 = (11941334343497851797041 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082E0U / q11EdgeS004G014082Y) = q11EdgeS004G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082E0LogK : Int := 2
def q11EdgeS004G014082E0LogDown : Rat := ((173351974447 : Rat) / 137438953472)
def q11EdgeS004G014082E0LogUp : Rat := ((1386815795577 : Rat) / 1099511627776)
def q11EdgeS004G014082E0LogY : Rat := ((35913020975 : Rat) / 310790927919)
theorem q11EdgeS004G014082E0LogK_exact : logRed q11EdgeS004G014082E0LogArgument = q11EdgeS004G014082E0LogK := by
  have hBridge1 : q11EdgeS004G014082E0LogArgument = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11845897907735754021513563246275208517434721 : Int) * 158423021471207775538130274569942953056355681 + (-59765000810291380831195817536192209908035643 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082E0LogArgument.num = (158423021471207775538130274569942953056355681 : Int) ∧ q11EdgeS004G014082E0LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (11845897907735754021513563246275208517434721) (-59765000810291380831195817536192209908035643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 158423021471207775538130274569942953056355681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (158423021471207775538130274569942953056355681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 158423021471207775538130274569942953056355681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158423021471207775538130274569942953056355681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082E0LogArgument / pow2z (2 : Int)) = N3.frac (158423021471207775538130274569942953056355681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (158423021471207775538130274569942953056355681 : Int) * 3 ≤ (4 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27142156371582465260140299421479813230932957 rfl
  have hBridge42 : (q11EdgeS004G014082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt45 : (2 : Int) * 125602805196301447968632780782827168100000000 ≤ (158423021471207775538130274569942953056355681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224063454021020430677125262144174522969067043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 158423021471207775538130274569942953056355681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G014082E0LogDown_exact : rdn (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK) = q11EdgeS004G014082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G014082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogArgument = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158423021471207775538130274569942953056355681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK) = N3.frac (158423021471207775538130274569942953056355681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1386815795576 : Int) * 125602805196301447968632780782827168100000000 ≤ (158423021471207775538130274569942953056355681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113720181297413573614131471345400753134995456 rfl
  have hInt18 : (158423021471207775538130274569942953056355681 : Int) * 1099511627776 < ((1386815795576 : Int)+1) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11882623898887874354501309437426414965004543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK)) = N3.frac (1386815795576) 1099511627776 := root129_rdn_cert (1386815795576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082E0LogDown = N3.frac (173351974447) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386815795576 : Int) * 137438953472 = (173351974447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK)) = q11EdgeS004G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082E0LogUp_exact : rup (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK) = q11EdgeS004G014082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G014082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogArgument = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158423021471207775538130274569942953056355681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (158423021471207775538130274569942953056355681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK) = N3.frac (158423021471207775538130274569942953056355681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1386815795577 : Int)-1) * 125602805196301447968632780782827168100000000 < (158423021471207775538130274569942953056355681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113720181297413573614131471345400753134995455 rfl
  have hInt18 : (158423021471207775538130274569942953056355681 : Int) * 1099511627776 ≤ (1386815795577 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11882623898887874354501309437426414965004544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK)) = N3.frac (1386815795577) 1099511627776 := root129_rup_cert (1386815795577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082E0LogUp = N3.frac (1386815795577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386815795577 : Int) * 1099511627776 = (1386815795577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082E0LogArgument / pow2z q11EdgeS004G014082E0LogK)) = q11EdgeS004G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082E0LogY_exact : logCoordinate q11EdgeS004G014082E0LogDown = q11EdgeS004G014082E0LogY := by
  have hBridge1 : q11EdgeS004G014082E0LogDown = N3.frac (173351974447) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((173351974447 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (35913020975 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082E0LogDown - (1 : Rat)) = N3.frac (35913020975) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((173351974447 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (310790927919 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082E0LogDown + (1 : Rat)) = N3.frac (310790927919) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35913020975 : Int) * 137438953472 * (310790927919 : Int) = (35913020975 : Int) * 137438953472 * (310790927919 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082E0LogDown - (1 : Rat)) / (q11EdgeS004G014082E0LogDown + (1 : Rat))) = N3.frac (35913020975) (310790927919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082E0LogDown = ((q11EdgeS004G014082E0LogDown - (1 : Rat)) / (q11EdgeS004G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082E0LogDown = N3.frac (35913020975) (310790927919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt23 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35913020975 : Int) * 310790927919 = (35913020975 : Int) * 310790927919 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082E0LogDown = q11EdgeS004G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082E0LogH0 : Rat := ((216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684 : Rat) / 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559)
def q11EdgeS004G014082E0LogH1 : Rat := ((750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973 : Rat) / 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919)
def q11EdgeS004G014082E0LogH2 : Rat := ((23353127114403588007544259946854507543114337535664305255622201583798304 : Rat) / 115651021626257953438080453460815631976171337568240988622014958445288395)
def q11EdgeS004G014082E0LogH3 : Rat := ((34568504021121754903898420079366976579060756477 : Rat) / 239465417226238002360643960381442846474696737839)
def q11EdgeS004G014082E0LogH4 : Rat := ((39781804271268174071548 : Rat) / 354167003214761196792057)
def q11EdgeS004G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082E0LogP1 : Rat := ((1289745075550789950625 : Rat) / 96591000876753053670561)
def q11EdgeS004G014082E0LogP2 : Rat := ((1663442359907512877659543413459489937890625 : Rat) / 9329821450372909182882232222653617395118054721)
def q11EdgeS004G014082E0LogP3 : Rat := ((2145416592153299524741466141710717441665885905750336660400390625 : Rat) / 901176791892919117699328208785576353061075357674605106145571104768481)
def q11EdgeS004G014082E0LogP4 : Rat := ((2767040484734675605897318212213837997188131455181890503118462669428980420074462890625 : Rat) / 87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841)
def q11EdgeS004G014082E0LogP5 : Rat := ((3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625 : Rat) / 8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801)
def q11EdgeS004G014082E0LogP6 : Rat := ((4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625 : Rat) / 812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361)
theorem q11EdgeS004G014082E0LogH6_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 6 0 = q11EdgeS004G014082E0LogH6 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082E0LogH5_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 5 1 = q11EdgeS004G014082E0LogH5 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96591000876753053670561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH6)) = q11EdgeS004G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 5 0 q11EdgeS004G014082E0LogH6 q11EdgeS004G014082E0LogH5 q11EdgeS004G014082E0LogH6_exact hBridge32
theorem q11EdgeS004G014082E0LogH4_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 4 2 = q11EdgeS004G014082E0LogH4 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH4 = N3.frac (39781804271268174071548) (354167003214761196792057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1062501009644283590376171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (1 : Int) * (1062501009644283590376171 : Int) = (1289745075550789950625 : Int) * 96591000876753053670561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH5) = N3.frac (1289745075550789950625) (1062501009644283590376171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1062501009644283590376171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354167003214761196792057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1062501009644283590376171 + (1289745075550789950625 : Int) * 9) * (354167003214761196792057 : Int) = (39781804271268174071548 : Int) * 9 * 1062501009644283590376171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH5)) = N3.frac (39781804271268174071548) (354167003214761196792057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354167003214761196792057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354167003214761196792057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39781804271268174071548 : Int) * 354167003214761196792057 = (39781804271268174071548 : Int) * 354167003214761196792057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH5)) = q11EdgeS004G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 4 1 q11EdgeS004G014082E0LogH5 q11EdgeS004G014082E0LogH4 q11EdgeS004G014082E0LogH5_exact hBridge32
theorem q11EdgeS004G014082E0LogH3_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 3 3 = q11EdgeS004G014082E0LogH3 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH3 = N3.frac (34568504021121754903898420079366976579060756477) (239465417226238002360643960381442846474696737839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH4 = N3.frac (39781804271268174071548) (354167003214761196792057) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354167003214761196792057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34209345318034000337234851483063263782099533977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (39781804271268174071548 : Int) * (34209345318034000337234851483063263782099533977 : Int) = (51308386155393509523366942329101828137317500 : Int) * 96591000876753053670561 * 354167003214761196792057 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH4) = N3.frac (51308386155393509523366942329101828137317500) (34209345318034000337234851483063263782099533977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34209345318034000337234851483063263782099533977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239465417226238002360643960381442846474696737839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34209345318034000337234851483063263782099533977 + (51308386155393509523366942329101828137317500 : Int) * 7) * (239465417226238002360643960381442846474696737839 : Int) = (34568504021121754903898420079366976579060756477 : Int) * 7 * 34209345318034000337234851483063263782099533977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH4)) = N3.frac (34568504021121754903898420079366976579060756477) (239465417226238002360643960381442846474696737839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239465417226238002360643960381442846474696737839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239465417226238002360643960381442846474696737839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34568504021121754903898420079366976579060756477 : Int) * 239465417226238002360643960381442846474696737839 = (34568504021121754903898420079366976579060756477 : Int) * 239465417226238002360643960381442846474696737839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH4)) = q11EdgeS004G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 3 2 q11EdgeS004G014082E0LogH4 q11EdgeS004G014082E0LogH3 q11EdgeS004G014082E0LogH4_exact hBridge32
theorem q11EdgeS004G014082E0LogH2_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 2 4 = q11EdgeS004G014082E0LogH2 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH2 = N3.frac (23353127114403588007544259946854507543114337535664305255622201583798304) (115651021626257953438080453460815631976171337568240988622014958445288395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH3 = N3.frac (34568504021121754903898420079366976579060756477) (239465417226238002360643960381442846474696737839) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239465417226238002360643960381442846474696737839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23130204325251590687616090692163126395234267513648197724402991689057679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (34568504021121754903898420079366976579060756477 : Int) * (23130204325251590687616090692163126395234267513648197724402991689057679 : Int) = (44584557830399463985633850938276229576014004403221506243841978948125 : Int) * 96591000876753053670561 * 239465417226238002360643960381442846474696737839 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH3) = N3.frac (44584557830399463985633850938276229576014004403221506243841978948125) (23130204325251590687616090692163126395234267513648197724402991689057679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23130204325251590687616090692163126395234267513648197724402991689057679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115651021626257953438080453460815631976171337568240988622014958445288395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23130204325251590687616090692163126395234267513648197724402991689057679 + (44584557830399463985633850938276229576014004403221506243841978948125 : Int) * 5) * (115651021626257953438080453460815631976171337568240988622014958445288395 : Int) = (23353127114403588007544259946854507543114337535664305255622201583798304 : Int) * 5 * 23130204325251590687616090692163126395234267513648197724402991689057679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH3)) = N3.frac (23353127114403588007544259946854507543114337535664305255622201583798304) (115651021626257953438080453460815631976171337568240988622014958445288395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115651021626257953438080453460815631976171337568240988622014958445288395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115651021626257953438080453460815631976171337568240988622014958445288395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23353127114403588007544259946854507543114337535664305255622201583798304 : Int) * 115651021626257953438080453460815631976171337568240988622014958445288395 = (23353127114403588007544259946854507543114337535664305255622201583798304 : Int) * 115651021626257953438080453460815631976171337568240988622014958445288395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH3)) = q11EdgeS004G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 2 3 q11EdgeS004G014082E0LogH3 q11EdgeS004G014082E0LogH2 q11EdgeS004G014082E0LogH3_exact hBridge32
theorem q11EdgeS004G014082E0LogH1_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 1 5 = q11EdgeS004G014082E0LogH1 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH1 = N3.frac (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973) (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH2 = N3.frac (23353127114403588007544259946854507543114337535664305255622201583798304) (115651021626257953438080453460815631976171337568240988622014958445288395) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115651021626257953438080453460815631976171337568240988622014958445288395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (23353127114403588007544259946854507543114337535664305255622201583798304 : Int) * (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) = (6023916138902731385068194615194701581782445266448262117346695484336028558269372932023748000 : Int) * 96591000876753053670561 * 115651021626257953438080453460815631976171337568240988622014958445288395 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH2) = N3.frac (6023916138902731385068194615194701581782445266448262117346695484336028558269372932023748000) (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 + (6023916138902731385068194615194701581782445266448262117346695484336028558269372932023748000 : Int) * 3) * (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) = (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973 : Int) * 3 * 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH2)) = N3.frac (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973) (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973 : Int) * 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 = (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973 : Int) * 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH2)) = q11EdgeS004G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 1 4 q11EdgeS004G014082E0LogH2 q11EdgeS004G014082E0LogH1 q11EdgeS004G014082E0LogH2_exact hBridge32
theorem q11EdgeS004G014082E0LogH0_exact : hsum (q11EdgeS004G014082E0LogY ^ 2) 0 6 = q11EdgeS004G014082E0LogH0 := by
  have hBridge1 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt2 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge6 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge8 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E0LogH0 = N3.frac (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684) (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E0LogH1 = N3.frac (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973) (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919) := rfl
  have hInt19 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1289745075550789950625 : Int) * (750747111558853954817026823637040451914952700294754914758103879242734345984049795048754843973 : Int) * (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) = (968272390117011425376895408484022695533430657494475684135867777037803471733000864533437398549015232954618248833125 : Int) * 96591000876753053670561 * 2234169586259853670295875887065537250999510765084919957922271551275194952277341266350193287919 := rfl
  have hBridge23 : ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH1) = N3.frac (968272390117011425376895408484022695533430657494475684135867777037803471733000864533437398549015232954618248833125) (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 + (968272390117011425376895408484022695533430657494475684135867777037803471733000864533437398549015232954618248833125 : Int) * 1) * (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) = (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684 : Int) * 1 * 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH1)) = N3.frac (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684) (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684 : Int) * 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 = (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684 : Int) * 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082E0LogY ^ 2) * q11EdgeS004G014082E0LogH1)) = q11EdgeS004G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 0 5 q11EdgeS004G014082E0LogH1 q11EdgeS004G014082E0LogH0 q11EdgeS004G014082E0LogH1_exact hBridge32
theorem q11EdgeS004G014082E0LogP0_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082E0LogP0 := by
  have hBridge1 : q11EdgeS004G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082E0LogP1_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082E0LogP1 := by
  have hBridge1 : q11EdgeS004G014082E0LogP1 = N3.frac (1289745075550789950625) (96591000876753053670561) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1289745075550789950625 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 1 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP0 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1289745075550789950625 : Int) * 96591000876753053670561 = (1289745075550789950625 : Int) * 96591000876753053670561 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP0 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 0 q11EdgeS004G014082E0LogP0 q11EdgeS004G014082E0LogP1 q11EdgeS004G014082E0LogP0_exact hBridge19
theorem q11EdgeS004G014082E0LogP2_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082E0LogP2 := by
  have hBridge1 : q11EdgeS004G014082E0LogP2 = N3.frac (1663442359907512877659543413459489937890625) (9329821450372909182882232222653617395118054721) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP1 = N3.frac (1289745075550789950625) (96591000876753053670561) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9329821450372909182882232222653617395118054721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1289745075550789950625 : Int) * (1289745075550789950625 : Int) * (9329821450372909182882232222653617395118054721 : Int) = (1663442359907512877659543413459489937890625 : Int) * 96591000876753053670561 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP1 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (1663442359907512877659543413459489937890625) (9329821450372909182882232222653617395118054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9329821450372909182882232222653617395118054721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9329821450372909182882232222653617395118054721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1663442359907512877659543413459489937890625 : Int) * 9329821450372909182882232222653617395118054721 = (1663442359907512877659543413459489937890625 : Int) * 9329821450372909182882232222653617395118054721 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP1 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 1 q11EdgeS004G014082E0LogP1 q11EdgeS004G014082E0LogP2 q11EdgeS004G014082E0LogP1_exact hBridge19
theorem q11EdgeS004G014082E0LogP3_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082E0LogP3 := by
  have hBridge1 : q11EdgeS004G014082E0LogP3 = N3.frac (2145416592153299524741466141710717441665885905750336660400390625) (901176791892919117699328208785576353061075357674605106145571104768481) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP2 = N3.frac (1663442359907512877659543413459489937890625) (9329821450372909182882232222653617395118054721) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (9329821450372909182882232222653617395118054721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (901176791892919117699328208785576353061075357674605106145571104768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1663442359907512877659543413459489937890625 : Int) * (1289745075550789950625 : Int) * (901176791892919117699328208785576353061075357674605106145571104768481 : Int) = (2145416592153299524741466141710717441665885905750336660400390625 : Int) * 9329821450372909182882232222653617395118054721 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP2 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (2145416592153299524741466141710717441665885905750336660400390625) (901176791892919117699328208785576353061075357674605106145571104768481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (901176791892919117699328208785576353061075357674605106145571104768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (901176791892919117699328208785576353061075357674605106145571104768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2145416592153299524741466141710717441665885905750336660400390625 : Int) * 901176791892919117699328208785576353061075357674605106145571104768481 = (2145416592153299524741466141710717441665885905750336660400390625 : Int) * 901176791892919117699328208785576353061075357674605106145571104768481 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP2 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 2 q11EdgeS004G014082E0LogP2 q11EdgeS004G014082E0LogP3 q11EdgeS004G014082E0LogP2_exact hBridge19
theorem q11EdgeS004G014082E0LogP4_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082E0LogP4 := by
  have hBridge1 : q11EdgeS004G014082E0LogP4 = N3.frac (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625) (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP3 = N3.frac (2145416592153299524741466141710717441665885905750336660400390625) (901176791892919117699328208785576353061075357674605106145571104768481) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (901176791892919117699328208785576353061075357674605106145571104768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2145416592153299524741466141710717441665885905750336660400390625 : Int) * (1289745075550789950625 : Int) * (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 : Int) = (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625 : Int) * 901176791892919117699328208785576353061075357674605106145571104768481 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP3 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625) (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625 : Int) * 87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 = (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625 : Int) * 87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP3 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 3 q11EdgeS004G014082E0LogP3 q11EdgeS004G014082E0LogP4 q11EdgeS004G014082E0LogP3_exact hBridge19
theorem q11EdgeS004G014082E0LogP5_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082E0LogP5 := by
  have hBridge1 : q11EdgeS004G014082E0LogP5 = N3.frac (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625) (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP4 = N3.frac (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625) (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2767040484734675605897318212213837997188131455181890503118462669428980420074462890625 : Int) * (1289745075550789950625 : Int) * (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 : Int) = (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625 : Int) * 87045568295838454686852307288267685103877042795516361996971618880851751387428880507150387841 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP4 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625) (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625 : Int) * 8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 = (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625 : Int) * 8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP4 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 4 q11EdgeS004G014082E0LogP4 q11EdgeS004G014082E0LogP5 q11EdgeS004G014082E0LogP4_exact hBridge19
theorem q11EdgeS004G014082E0LogP6_exact : (q11EdgeS004G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082E0LogP6 := by
  have hBridge1 : q11EdgeS004G014082E0LogP6 = N3.frac (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625) (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361) := rfl
  have hBridge2 : q11EdgeS004G014082E0LogP5 = N3.frac (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625) (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801) := rfl
  have hBridge3 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hInt4 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge8 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge10 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge9.trans hBridge8
  have hInt11 : (8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3568776839036218636393095163108178260646429495186426318621952240074155021283163468970762596225738525390625 : Int) * (1289745075550789950625 : Int) * (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 : Int) = (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625 : Int) * 8407818563580799988523486876806713360221801464256607520171004425622642343453644994754251179072019411486099794048801 * 96591000876753053670561 := rfl
  have hBridge15 : (q11EdgeS004G014082E0LogP5 * (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625) (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625 : Int) * 812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 = (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625 : Int) * 812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 := rfl
  have hBridge19 : (q11EdgeS004G014082E0LogP5 * (q11EdgeS004G014082E0LogY ^ 2)) = q11EdgeS004G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0LogY ^ 2) 5 q11EdgeS004G014082E0LogP5 q11EdgeS004G014082E0LogP6 q11EdgeS004G014082E0LogP5_exact hBridge19
def q11EdgeS004G014082E0LogPositive : QI := ⟨((1779492036845 : Rat) / 1099511627776), ((889746018425 : Rat) / 549755813888)⟩
theorem q11EdgeS004G014082E0LogPositive_exact : logPos q11EdgeS004G014082E0LogArgument q11EdgeS004G014082E0LogK = q11EdgeS004G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082E0LogArgument q11EdgeS004G014082E0LogK q11EdgeS004G014082E0LogDown q11EdgeS004G014082E0LogUp q11EdgeS004G014082E0LogY q11EdgeS004G014082E0LogH0 q11EdgeS004G014082E0LogP6 q11EdgeS004G014082E0LogPositive
    q11EdgeS004G014082E0LogDown_exact q11EdgeS004G014082E0LogUp_exact q11EdgeS004G014082E0LogY_exact q11EdgeS004G014082E0LogH0_exact q11EdgeS004G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0LogDown = N3.frac (173351974447) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G014082E0LogUp = N3.frac (1386815795577) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082E0LogY = N3.frac (35913020975) (310790927919) := rfl
  have hBridge7 : q11EdgeS004G014082E0LogH0 = N3.frac (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684) (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559) := rfl
  have hBridge8 : q11EdgeS004G014082E0LogP6 = N3.frac (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625) (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (173351974447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173351974446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (310790927919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310790927918 rfl
  have hInt15 : (0 : Int) * 310790927919 ≤ (35913020975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35913020975 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35913020975 : Int) * (216768948855357544464146391913189665607893001573414068701858314701352290287043222396559217661397513461097846296085684 : Int) * (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) = (7784827806971157735465384508248950840129497491061727451649928677347815661942872016659220951703359348741251800558651229889221900 : Int) * 310790927919 * 215800676465240533038769496504705642912359570915919593017722446924314486815310221532025780262848498228143228047252559 := rfl
  have hBridge21 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0) = N3.frac (7784827806971157735465384508248950840129497491061727451649928677347815661942872016659220951703359348741251800558651229889221900) (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7784827806971157735465384508248950840129497491061727451649928677347815661942872016659220951703359348741251800558651229889221900 : Int) * (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) = (15569655613942315470930769016497901680258994982123454903299857354695631323885744033318441903406718697482503601117302459778443800 : Int) * 1 * 67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) = N3.frac (15569655613942315470930769016497901680258994982123454903299857354695631323885744033318441903406718697482503601117302459778443800) (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (252399407249699519152884740306996935813547863510349297896835557906526682578015876260645492666388362929660109995260395262627017350761385173711646171759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35913020975 : Int) * (4602812353886677151875612685950752316870078583466574833529319115724844665838032255036105808694569901304092378675937652587890625 : Int) * (252399407249699519152884740306996935813547863510349297896835557906526682578015876260645492666388362929660109995260395262627017350761385173711646171759 : Int) = (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 310790927919 * 812119610246413652018968346851274152727202738302749685471379918881378854171083022888310361235323774282502015992381407471488071736611047361 := rfl
  have hBridge31 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) = N3.frac (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375) (252399407249699519152884740306996935813547863510349297896835557906526682578015876260645492666388362929660109995260395262627017350761385173711646171759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (310790927919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (35913020975 : Int) * (35913020975 : Int) * (96591000876753053670561 : Int) = (1289745075550789950625 : Int) * 310790927919 * 310790927919 := rfl
  have hBridge36 : (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) = N3.frac (1289745075550789950625) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082E0LogY ^ 2) = (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogY) := pow_two q11EdgeS004G014082E0LogY
  have hBridge38 : (q11EdgeS004G014082E0LogY ^ 2) = N3.frac (1289745075550789950625) (96591000876753053670561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 96591000876753053670561 - (1289745075550789950625 : Int) * 1) * (96591000876753053670561 : Int) = (95301255801202263719936 : Int) * 1 * 96591000876753053670561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2)) = N3.frac (95301255801202263719936) (96591000876753053670561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (252399407249699519152884740306996935813547863510349297896835557906526682578015876260645492666388362929660109995260395262627017350761385173711646171759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (96591000876753053670561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (249029208270318354650350358170474401744153521424944598825193324436324828993557520253393417105348897572067866429477597327076487729058519329411782672384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95301255801202263719936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 96591000876753053670561 * (249029208270318354650350358170474401744153521424944598825193324436324828993557520253393417105348897572067866429477597327076487729058519329411782672384 : Int) = (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 252399407249699519152884740306996935813547863510349297896835557906526682578015876260645492666388362929660109995260395262627017350761385173711646171759 * (95301255801202263719936 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))) = N3.frac (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375) (249029208270318354650350358170474401744153521424944598825193324436324828993557520253393417105348897572067866429477597327076487729058519329411782672384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (249029208270318354650350358170474401744153521424944598825193324436324828993557520253393417105348897572067866429477597327076487729058519329411782672384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * (124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 : Int) = (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 1 * 249029208270318354650350358170474401744153521424944598825193324436324828993557520253393417105348897572067866429477597327076487729058519329411782672384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2)))) = N3.frac (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375) (124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G014082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G014082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1386815795577 : Int) * 137438953472 - (173351974447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1386815795576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173351974447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1386815795576 : Int) = (1 : Int) * 1099511627776 * (173351974447 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) / q11EdgeS004G014082E0LogDown) = N3.frac (1) (1386815795576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15569655613942315470930769016497901680258994982123454903299857354695631323885744033318441903406718697482503601117302459778443800 : Int) * 124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 - (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721) * (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) = (2225711598588684058785114749685991242633984885612761107277533837817684167465165621099071075537365161743698738770339479107050784279687421505469097223325 : Int) * 67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 * 124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) = N3.frac (2225711598588684058785114749685991242633984885612761107277533837817684167465165621099071075537365161743698738770339479107050784279687421505469097223325) (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2225711598588684058785114749685991242633984885612761107277533837817684167465165621099071075537365161743698738770339479107050784279687421505469097223325 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) * (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Int) = (7399073317046866844376696042970752283301585690858727627164389632983151551752155278193187147575918693857734905473114918202324684571328910460958968475508970982765477953 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogK : Rat) * L2.lo)) = N3.frac (7399073317046866844376696042970752283301585690858727627164389632983151551752155278193187147575918693857734905473114918202324684571328910460958968475508970982765477953) (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15569655613942315470930769016497901680258994982123454903299857354695631323885744033318441903406718697482503601117302459778443800 : Int) * 124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 + (165300896609121359328362138981525455772784978517933390207945570680494798812858118327838217289967426234137549448726591645181179046630859375 : Int) * 67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721) * (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) = (2225711598614140396862919439022559012037139805801769993969295579909707785349961820116251225759852247206353722410396661722154679393045323078650249567075 : Int) * 67068892484180010212649348620649893910687696638739335043170792691602926920304554925783746023720680486440261205241649190157294721 * 124514604135159177325175179085237200872076760712472299412596662218162414496778760126696708552674448786033933214738798663538243864529259664705891336192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) = N3.frac (2225711598614140396862919439022559012037139805801769993969295579909707785349961820116251225759852247206353722410396661722154679393045323078650249567075) (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1386815795576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2225711598614140396862919439022559012037139805801769993969295579909707785349961820116251225759852247206353722410396661722154679393045323078650249567075 : Int) * 1386815795576 + (1 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) * (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) = (2225711598621053805658083279212325611025333261912464550815686489606008712616029749354825291242238092718519731120671692762175729642217254260790932233059 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 * 1386815795576 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) / q11EdgeS004G014082E0LogDown)) = N3.frac (2225711598621053805658083279212325611025333261912464550815686489606008712616029749354825291242238092718519731120671692762175729642217254260790932233059) (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2225711598621053805658083279212325611025333261912464550815686489606008712616029749354825291242238092718519731120671692762175729642217254260790932233059 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784) * (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Int) = (7399073317062301942496500319705652224602657503430648962610009441627467881355543117623686809754614782664999369597529399731643575656762683382285951243029639960676810687 : Int) * 9587624518407256654038488789563264467149910574860367054769942990798505916251964529755646558555932556524612857534887497092444777568752994182353632886784 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) / q11EdgeS004G014082E0LogDown)) + ((q11EdgeS004G014082E0LogK : Rat) * L2.hi)) = N3.frac (7399073317062301942496500319705652224602657503430648962610009441627467881355543117623686809754614782664999369597529399731643575656762683382285951243029639960676810687) (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1779492036845 : Int) * 4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 ≤ (7399073317046866844376696042970752283301585690858727627164389632983151551752155278193187147575918693857734905473114918202324684571328910460958968475508970982765477953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3101500603561195005925099091969832847067040501364986289049343510254289686915024259917264536353650022393518190562727733248326690168859539781367635351221106161670422528 rfl
  have hInt114 : (7399073317046866844376696042970752283301585690858727627164389632983151551752155278193187147575918693857734905473114918202324684571328910460958968475508970982765477953 : Int) * 1099511627776 < ((1779492036845 : Int)+1) * 4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1470235025714726173864677132911942278031145311995402969702498507300234694842695032606904698187257149106026362018528893401741963685869633012189356648778893838329577471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogK : Rat) * L2.lo))) = N3.frac (1779492036845) 1099511627776 := root129_rdn_cert (1779492036845 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1779492036850 : Int)-1) * 4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 < (7399073317062301942496500319705652224602657503430648962610009441627467881355543117623686809754614782664999369597529399731643575656762683382285951243029639960676810687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785627945045787662082195080871052281098305855560591385783858812914891976356547472936826791870026619550661149446201032580595222523324457274491798978976749119562842111 rfl
  have hInt118 : (7399073317062301942496500319705652224602657503430648962610009441627467881355543117623686809754614782664999369597529399731643575656762683382285951243029639960676810687 : Int) * 1099511627776 ≤ (1779492036850 : Int) * 4571735629275921179789776224881775125098185813360389258751842017554524381757719292524169234540907171499544552581256626650068653854729172793556992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2786107684230133517707581144010722843999879957799797872967983204639632405401171819587342442670880551948883403135055594069473431331404715519065193021023250880437157888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) / q11EdgeS004G014082E0LogDown)) + ((q11EdgeS004G014082E0LogK : Rat) * L2.hi))) = N3.frac (1779492036850) 1099511627776 := root129_rup_cert (1779492036850 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082E0LogPositive.lo = N3.frac (1779492036845) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G014082E0LogPositive.hi = N3.frac (889746018425) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1779492036845 : Int) * 1099511627776 = (1779492036845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogK : Rat) * L2.lo))) = q11EdgeS004G014082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1779492036850 : Int) * 549755813888 = (889746018425 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E0LogY * q11EdgeS004G014082E0LogP6) / ((1 : Rat) - (q11EdgeS004G014082E0LogY ^ 2))))) + ((q11EdgeS004G014082E0LogUp - q11EdgeS004G014082E0LogDown) / q11EdgeS004G014082E0LogDown)) + ((q11EdgeS004G014082E0LogK : Rat) * L2.hi))) = q11EdgeS004G014082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082E0LogValue : QI := ⟨((1779492036845 : Rat) / 1099511627776), ((889746018425 : Rat) / 549755813888)⟩
theorem q11EdgeS004G014082E0LogValue_exact : logI q11EdgeS004G014082E0LogArgument = q11EdgeS004G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082E0LogArgument q11EdgeS004G014082E0LogK q11EdgeS004G014082E0LogPositive q11EdgeS004G014082E0LogValue q11EdgeS004G014082E0LogK_exact q11EdgeS004G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0LogArgument = N3.frac (158423021471207775538130274569942953056355681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (158423021471207775538130274569942953056355681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158423021471207775538130274569942953056355680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082E0LogPositive.lo = N3.frac (1779492036845) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082E0LogPositive.hi = N3.frac (889746018425) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G014082E0LogValue.lo = N3.frac (1779492036845) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082E0LogValue.hi = N3.frac (889746018425) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1779492036845 : Int) * 1099511627776 = (1779492036845 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082E0LogPositive.lo = q11EdgeS004G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (889746018425 : Int) * 549755813888 = (889746018425 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G014082E0LogPositive.hi = q11EdgeS004G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082E0AtanMagnitude : Rat := ((11941334343497851797041 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082E0AtanReduced : Rat := ((3978386050650000000000 : Rat) / 11941334343497851797041)
def q11EdgeS004G014082E0AtanRatio : Rat := ((3972209859102148202959 : Rat) / 51743723424641407188164)
def q11EdgeS004G014082E0AtanDown : Rat := ((21101549323 : Rat) / 274877906944)
def q11EdgeS004G014082E0AtanUp : Rat := ((84406197293 : Rat) / 1099511627776)
def q11EdgeS004G014082E0AtanIndex : Nat := 1
theorem q11EdgeS004G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082E0AtanArgument = q11EdgeS004G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082E0AtanArgument = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (11941334343497851797041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11941334343497851797041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082E0AtanMagnitude = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11941334343497851797041 : Int) * 3978386050650000000000 = (11941334343497851797041 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082E0AtanArgument = q11EdgeS004G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082E0AtanMagnitude = q11EdgeS004G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G014082E0AtanMagnitude = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (11941334343497851797041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7962948292847851797040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (11941334343497851797041 : Int) = (3978386050650000000000 : Int) * 1 * (11941334343497851797041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082E0AtanMagnitude) = N3.frac (3978386050650000000000) (11941334343497851797041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082E0AtanReduced = N3.frac (3978386050650000000000) (11941334343497851797041) := rfl
  have hInt14 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 11941334343497851797041 = (3978386050650000000000 : Int) * 11941334343497851797041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082E0AtanMagnitude) = q11EdgeS004G014082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082E0AtanIndex_exact : atIdx q11EdgeS004G014082E0AtanReduced = q11EdgeS004G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G014082E0AtanReduced = N3.frac (3978386050650000000000) (11941334343497851797041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11941334343497851797041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11941334343497851797040 rfl
  have hInt12 : (1 : Int) * 11941334343497851797041 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19885754061702148202959 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11941334343497851797041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11941334343497851797040 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3978386050650000000000 : Int) * 8 < (3 : Int) * 11941334343497851797041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3996914625293555391122 rfl
  have hBridge25 : q11EdgeS004G014082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082E0AtanIndex]
theorem q11EdgeS004G014082E0AtanRatio_exact : (q11EdgeS004G014082E0AtanReduced - (q11EdgeS004G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082E0AtanReduced * ((q11EdgeS004G014082E0AtanIndex : Rat) / 4)) = q11EdgeS004G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G014082E0AtanReduced = N3.frac (3978386050650000000000) (11941334343497851797041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47765337373991407188164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 4 - (1 : Int) * 11941334343497851797041) * (47765337373991407188164 : Int) = (3972209859102148202959 : Int) * 11941334343497851797041 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082E0AtanReduced - ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3972209859102148202959) (47765337373991407188164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (1 : Int) * (11941334343497851797041 : Int) = (994596512662500000000 : Int) * 11941334343497851797041 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082E0AtanReduced * ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (11941334343497851797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11941334343497851797041 + (994596512662500000000 : Int) * 1) * (11941334343497851797041 : Int) = (12935930856160351797041 : Int) * 1 * 11941334343497851797041 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082E0AtanReduced * ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12935930856160351797041) (11941334343497851797041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47765337373991407188164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11941334343497851797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51743723424641407188164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12935930856160351797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3972209859102148202959 : Int) * 11941334343497851797041 * (51743723424641407188164 : Int) = (3972209859102148202959 : Int) * 47765337373991407188164 * (12935930856160351797041 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082E0AtanReduced - ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082E0AtanReduced * ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3972209859102148202959) (51743723424641407188164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082E0AtanRatio = N3.frac (3972209859102148202959) (51743723424641407188164) := rfl
  have hInt35 : (51743723424641407188164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51743723424641407188164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3972209859102148202959 : Int) * 51743723424641407188164 = (3972209859102148202959 : Int) * 51743723424641407188164 := rfl
  have hBridge38 : ((q11EdgeS004G014082E0AtanReduced - ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082E0AtanReduced * ((q11EdgeS004G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082E0AtanDown_exact : rdn q11EdgeS004G014082E0AtanRatio = q11EdgeS004G014082E0AtanDown := by
  have hBridge1 : q11EdgeS004G014082E0AtanRatio = N3.frac (3972209859102148202959) (51743723424641407188164) := rfl
  have hInt2 : 0 < (51743723424641407188164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84406197292 : Int) * 51743723424641407188164 ≤ (3972209859102148202959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46314071017165758537296 rfl
  have hInt4 : (3972209859102148202959 : Int) * 1099511627776 < ((84406197292 : Int)+1) * 51743723424641407188164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5429652407475648650867 rfl
  have hBridge5 : (rdn q11EdgeS004G014082E0AtanRatio) = N3.frac (84406197292) 1099511627776 := root129_rdn_cert (84406197292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84406197292 : Int) * 274877906944 = (21101549323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082E0AtanRatio) = q11EdgeS004G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082E0AtanUp_exact : rup q11EdgeS004G014082E0AtanRatio = q11EdgeS004G014082E0AtanUp := by
  have hBridge1 : q11EdgeS004G014082E0AtanRatio = N3.frac (3972209859102148202959) (51743723424641407188164) := rfl
  have hInt2 : 0 < (51743723424641407188164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84406197293 : Int)-1) * 51743723424641407188164 < (3972209859102148202959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46314071017165758537295 rfl
  have hInt4 : (3972209859102148202959 : Int) * 1099511627776 ≤ (84406197293 : Int) * 51743723424641407188164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5429652407475648650868 rfl
  have hBridge5 : (rup q11EdgeS004G014082E0AtanRatio) = N3.frac (84406197293) 1099511627776 := root129_rup_cert (84406197293 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082E0AtanUp = N3.frac (84406197293) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84406197293 : Int) * 1099511627776 = (84406197293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082E0AtanRatio) = q11EdgeS004G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082E0AtanH0 : Rat := ((8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G014082E0AtanH1 : Rat := ((37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G014082E0AtanH2 : Rat := ((297679302307609885316793060925813099567685091298188127197574804442528653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G014082E0AtanH3 : Rat := ((562611984960664660268630289917351824318041865999 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G014082E0AtanH4 : Rat := ((827129022530578541785535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082E0AtanP1 : Rat := ((445275383831001758329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G014082E0AtanP2 : Rat := ((198270167445845942117801752359889720872241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G014082E0AtanP3 : Rat := ((88284824911686041407183239186863863562455988600668282566645289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G014082E0AtanP4 : Rat := ((39311059299003787998716378329486188632013981564357484012646527121963539285844362081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G014082E0AtanP5 : Rat := ((17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G014082E0AtanP6 : Rat := ((7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G014082E0AtanH6_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 6 0 = q11EdgeS004G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082E0AtanH5_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 5 1 = q11EdgeS004G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-445275383831001758329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH6)) = q11EdgeS004G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 5 0 q11EdgeS004G014082E0AtanH6 q11EdgeS004G014082E0AtanH5 q11EdgeS004G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_595a46ba6b011230 : q11EdgeS004G014082E0AtanH4 = N3.frac (827129022530578541785535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanH4_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 4 2 = q11EdgeS004G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH4 = N3.frac (827129022530578541785535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_595a46ba6b011230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-445275383831001758329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-445275383831001758329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH5) = N3.frac (-445275383831001758329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-445275383831001758329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827129022530578541785535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH5)) = N3.frac (827129022530578541785535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827129022530578541785535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827129022530578541785535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH5)) = q11EdgeS004G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 4 1 q11EdgeS004G014082E0AtanH5 q11EdgeS004G014082E0AtanH4 q11EdgeS004G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ae27987d43eca2e : q11EdgeS004G014082E0AtanH3 = N3.frac (562611984960664660268630289917351824318041865999) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanH3_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 3 3 = q11EdgeS004G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH3 = N3.frac (562611984960664660268630289917351824318041865999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8ae27987d43eca2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH4 = N3.frac (827129022530578541785535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_595a46ba6b011230
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-445275383831001758329 : Int) * (827129022530578541785535 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-368300192985064661492993426378321384217971015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH4) = N3.frac (-368300192985064661492993426378321384217971015) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-368300192985064661492993426378321384217971015 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562611984960664660268630289917351824318041865999 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH4)) = N3.frac (562611984960664660268630289917351824318041865999) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562611984960664660268630289917351824318041865999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562611984960664660268630289917351824318041865999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH4)) = q11EdgeS004G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 3 2 q11EdgeS004G014082E0AtanH4 q11EdgeS004G014082E0AtanH3 q11EdgeS004G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f193e89c2df9af4 : q11EdgeS004G014082E0AtanH2 = N3.frac (297679302307609885316793060925813099567685091298188127197574804442528653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanH2_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 2 4 = q11EdgeS004G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH2 = N3.frac (297679302307609885316793060925813099567685091298188127197574804442528653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f193e89c2df9af4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH3 = N3.frac (562611984960664660268630289917351824318041865999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8ae27987d43eca2e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-445275383831001758329 : Int) * (562611984960664660268630289917351824318041865999 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-250517267551281745294960471812113068320713211788348094580405200155671 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH3) = N3.frac (-250517267551281745294960471812113068320713211788348094580405200155671) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-250517267551281745294960471812113068320713211788348094580405200155671 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297679302307609885316793060925813099567685091298188127197574804442528653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH3)) = N3.frac (297679302307609885316793060925813099567685091298188127197574804442528653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297679302307609885316793060925813099567685091298188127197574804442528653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297679302307609885316793060925813099567685091298188127197574804442528653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH3)) = q11EdgeS004G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 2 3 q11EdgeS004G014082E0AtanH3 q11EdgeS004G014082E0AtanH2 q11EdgeS004G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16cf31b3930121ec : q11EdgeS004G014082E0AtanH1 = N3.frac (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanH1_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 1 5 = q11EdgeS004G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH1 = N3.frac (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16cf31b3930121ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH2 = N3.frac (297679302307609885316793060925813099567685091298188127197574804442528653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f193e89c2df9af4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-445275383831001758329 : Int) * (297679302307609885316793060925813099567685091298188127197574804442528653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-132549265593565799134794868471120835317194823815958546160906068672313217129298730269963900837 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH2) = N3.frac (-132549265593565799134794868471120835317194823815958546160906068672313217129298730269963900837) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-132549265593565799134794868471120835317194823815958546160906068672313217129298730269963900837 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH2)) = N3.frac (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH2)) = q11EdgeS004G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 1 4 q11EdgeS004G014082E0AtanH2 q11EdgeS004G014082E0AtanH1 q11EdgeS004G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_672d21167977d5aa : q11EdgeS004G014082E0AtanH0 = N3.frac (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanH0_exact : hsum (-q11EdgeS004G014082E0AtanDown ^ 2) 0 6 = q11EdgeS004G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge8 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (-445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E0AtanH0 = N3.frac (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_672d21167977d5aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E0AtanH1 = N3.frac (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16cf31b3930121ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-445275383831001758329 : Int) * (37511875577067737075106081453334187580913941091130543365594969435396653202497163599999219607643 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16703114795799617205823121244112794224007104248780790607672015401506143595711732261240283155728873669248146487308547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH1) = N3.frac (-16703114795799617205823121244112794224007104248780790607672015401506143595711732261240283155728873669248146487308547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16703114795799617205823121244112794224007104248780790607672015401506143595711732261240283155728873669248146487308547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH1)) = N3.frac (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082E0AtanDown ^ 2)) * q11EdgeS004G014082E0AtanH1)) = q11EdgeS004G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E0AtanDown ^ 2) 0 5 q11EdgeS004G014082E0AtanH1 q11EdgeS004G014082E0AtanH0 q11EdgeS004G014082E0AtanH1_exact hBridge33
theorem q11EdgeS004G014082E0AtanP0_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6c77509bfda5125 : q11EdgeS004G014082E0AtanP1 = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP1_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP1 = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c6c77509bfda5125
  have hBridge2 : q11EdgeS004G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP0 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445275383831001758329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (445275383831001758329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP0 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 0 q11EdgeS004G014082E0AtanP0 q11EdgeS004G014082E0AtanP1 q11EdgeS004G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92993d7c52c7202e : q11EdgeS004G014082E0AtanP2 = N3.frac (198270167445845942117801752359889720872241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP2_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP2 = N3.frac (198270167445845942117801752359889720872241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92993d7c52c7202e
  have hBridge2 : q11EdgeS004G014082E0AtanP1 = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c6c77509bfda5125
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (445275383831001758329 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (198270167445845942117801752359889720872241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP1 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (198270167445845942117801752359889720872241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198270167445845942117801752359889720872241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (198270167445845942117801752359889720872241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP1 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 1 q11EdgeS004G014082E0AtanP1 q11EdgeS004G014082E0AtanP2 q11EdgeS004G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a89908da839eb2c5 : q11EdgeS004G014082E0AtanP3 = N3.frac (88284824911686041407183239186863863562455988600668282566645289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP3_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP3 = N3.frac (88284824911686041407183239186863863562455988600668282566645289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a89908da839eb2c5
  have hBridge2 : q11EdgeS004G014082E0AtanP2 = N3.frac (198270167445845942117801752359889720872241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92993d7c52c7202e
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198270167445845942117801752359889720872241 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (88284824911686041407183239186863863562455988600668282566645289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP2 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (88284824911686041407183239186863863562455988600668282566645289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88284824911686041407183239186863863562455988600668282566645289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (88284824911686041407183239186863863562455988600668282566645289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP2 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 2 q11EdgeS004G014082E0AtanP2 q11EdgeS004G014082E0AtanP3 q11EdgeS004G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a320b44dba9f865a : q11EdgeS004G014082E0AtanP4 = N3.frac (39311059299003787998716378329486188632013981564357484012646527121963539285844362081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP4_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP4 = N3.frac (39311059299003787998716378329486188632013981564357484012646527121963539285844362081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a320b44dba9f865a
  have hBridge2 : q11EdgeS004G014082E0AtanP3 = N3.frac (88284824911686041407183239186863863562455988600668282566645289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a89908da839eb2c5
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88284824911686041407183239186863863562455988600668282566645289 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (39311059299003787998716378329486188632013981564357484012646527121963539285844362081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP3 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (39311059299003787998716378329486188632013981564357484012646527121963539285844362081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39311059299003787998716378329486188632013981564357484012646527121963539285844362081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (39311059299003787998716378329486188632013981564357484012646527121963539285844362081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP3 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 3 q11EdgeS004G014082E0AtanP3 q11EdgeS004G014082E0AtanP4 q11EdgeS004G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d3325a40897973e : q11EdgeS004G014082E0AtanP5 = N3.frac (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP5_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP5 = N3.frac (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d3325a40897973e
  have hBridge2 : q11EdgeS004G014082E0AtanP4 = N3.frac (39311059299003787998716378329486188632013981564357484012646527121963539285844362081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a320b44dba9f865a
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39311059299003787998716378329486188632013981564357484012646527121963539285844362081 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP4 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP4 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 4 q11EdgeS004G014082E0AtanP4 q11EdgeS004G014082E0AtanP5 q11EdgeS004G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05c7bf7ef3c348d9 : q11EdgeS004G014082E0AtanP6 = N3.frac (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanP6_exact : (q11EdgeS004G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G014082E0AtanP6 = N3.frac (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_05c7bf7ef3c348d9
  have hBridge2 : q11EdgeS004G014082E0AtanP5 = N3.frac (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d3325a40897973e
  have hBridge3 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21101549323 : Int) * (21101549323 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (445275383831001758329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E0AtanDown ^ 2) = (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanDown) := pow_two q11EdgeS004G014082E0AtanDown
  have hBridge10 : (q11EdgeS004G014082E0AtanDown ^ 2) = N3.frac (445275383831001758329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17504247018167182618826972853999721223104086162748407663140818497491973178646983785572685851742333522649 : Int) * (445275383831001758329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E0AtanP5 * (q11EdgeS004G014082E0AtanDown ^ 2)) = N3.frac (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E0AtanP5 * (q11EdgeS004G014082E0AtanDown ^ 2)) = q11EdgeS004G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E0AtanDown ^ 2) 5 q11EdgeS004G014082E0AtanP5 q11EdgeS004G014082E0AtanP6 q11EdgeS004G014082E0AtanP5_exact hBridge19
def q11EdgeS004G014082E0AtanSeries : QI := ⟨((176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157 : Rat) / (45045 * 2 ^ 494)), ((176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G014082E0AtanShifted : QI := ⟨((70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G014082E0AtanPositive : QI := ⟨((274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G014082E0AtanValue : QI := ⟨((343377740777 : Rat) / 274877906944), ((686755481555 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ac1074894776ac2e : q11EdgeS004G014082E0AtanSeries.lo = N3.frac (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a4931106e96b475 : q11EdgeS004G014082E0AtanSeries.hi = N3.frac (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanSeries_exact : atser q11EdgeS004G014082E0AtanRatio = q11EdgeS004G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082E0AtanRatio q11EdgeS004G014082E0AtanDown q11EdgeS004G014082E0AtanUp q11EdgeS004G014082E0AtanH0 q11EdgeS004G014082E0AtanP6 q11EdgeS004G014082E0AtanSeries
    q11EdgeS004G014082E0AtanDown_exact q11EdgeS004G014082E0AtanUp_exact q11EdgeS004G014082E0AtanH0_exact q11EdgeS004G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0AtanDown = N3.frac (21101549323) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G014082E0AtanUp = N3.frac (84406197293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082E0AtanH0 = N3.frac (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_672d21167977d5aa
  have hBridge7 : q11EdgeS004G014082E0AtanP6 = N3.frac (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_05c7bf7ef3c348d9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21101549323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21101549323 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21101549323 : Int) * (8516293852110879787203356500443238570438573931511392503419880274955457977544152940773161752667785669792937227663511293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (179706994769479397494595371425255670055965577557569672847327049800727398141201769689980370478576406144328256106584463596607004639 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) = N3.frac (179706994769479397494595371425255670055965577557569672847327049800727398141201769689980370478576406144328256106584463596607004639) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21101549323 : Int) * (7794210309687060248951207311424590370597020151858111655473808166719140990695840714935018329956503421644292815133879545893521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) = N3.frac (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat)) = N3.frac (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((179706994769479397494595371425255670055965577557569672847327049800727398141201769689980370478576406144328256106584463596607004639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) - ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat))) = N3.frac (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((179706994769479397494595371425255670055965577557569672847327049800727398141201769689980370478576406144328256106584463596607004639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (164469913283696606538116560102424215100223869691258893195621745964664160703359366937152872029486245396445310600002080086012975487636283 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (176517596078017561335145907206017184548790423211131336968696344868642378952496279334522055486022155111332921597175118093876761096809101822825297273555347 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) + ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat))) = N3.frac (176517596078017561335145907206017184548790423211131336968696344868642378952496279334522055486022155111332921597175118093876761096809101822825297273555347) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84406197293 : Int) * 274877906944 - (21101549323 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G014082E0AtanUp - q11EdgeS004G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((176517596078017561335145907206017184548790423211131336968696344868642378952496279334522055486022155111332921597175118093876761096809101822825297273555347 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) + ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G014082E0AtanUp - q11EdgeS004G014082E0AtanDown)) = N3.frac (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082E0AtanSeries.lo = N3.frac (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac1074894776ac2e
  have hBridge52 : q11EdgeS004G014082E0AtanSeries.hi = N3.frac (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a4931106e96b475
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) - ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat))) = q11EdgeS004G014082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanH0) + ((q11EdgeS004G014082E0AtanDown * q11EdgeS004G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G014082E0AtanUp - q11EdgeS004G014082E0AtanDown)) = q11EdgeS004G014082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6caa08707496d775 : q11EdgeS004G014082E0AtanShifted.lo = N3.frac (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9c0be55863a2f74 : q11EdgeS004G014082E0AtanShifted.hi = N3.frac (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanShifted_exact : atanS q11EdgeS004G014082E0AtanReduced = q11EdgeS004G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082E0AtanReduced q11EdgeS004G014082E0AtanRatio q11EdgeS004G014082E0AtanIndex q11EdgeS004G014082E0AtanSeries q11EdgeS004G014082E0AtanShifted
    q11EdgeS004G014082E0AtanIndex_exact q11EdgeS004G014082E0AtanRatio_exact q11EdgeS004G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082E0AtanSeries.lo = N3.frac (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac1074894776ac2e
  have hBridge9 : q11EdgeS004G014082E0AtanSeries.hi = N3.frac (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a4931106e96b475
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (176517596078016421558646851188533875401028913411320692417279384444512533293796744211888381205609280641929757257494520727874303082394105752905167954114157 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082E0AtanSeries.lo) = N3.frac (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (176517596080112950156643226398644019168074593723128762574594600358266681417910160725438408091220764767614616305058929152165033735850130055168397893044627 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082E0AtanSeries.hi) = N3.frac (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082E0AtanShifted.lo = N3.frac (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6caa08707496d775
  have hBridge21 : q11EdgeS004G014082E0AtanShifted.hi = N3.frac (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9c0be55863a2f74
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082E0AtanSeries.lo) = q11EdgeS004G014082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082E0AtanSeries.hi) = q11EdgeS004G014082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b34592c07e1e3b9 : q11EdgeS004G014082E0AtanPositive.lo = N3.frac (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf700415cca24340 : q11EdgeS004G014082E0AtanPositive.hi = N3.frac (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E0AtanPositive_exact : atanP q11EdgeS004G014082E0AtanMagnitude = q11EdgeS004G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082E0AtanMagnitude q11EdgeS004G014082E0AtanReduced q11EdgeS004G014082E0AtanShifted q11EdgeS004G014082E0AtanPositive
    q11EdgeS004G014082E0AtanReduced_exact q11EdgeS004G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0AtanMagnitude = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (11941334343497851797041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7962948292847851797040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082E0AtanShifted.lo = N3.frac (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6caa08707496d775
  have hBridge24 : q11EdgeS004G014082E0AtanShifted.hi = N3.frac (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9c0be55863a2f74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (70660115202147109154011785603307637144401318672863698387973778333063722440732398489698826212114519494365694296803690442951753847131245592329693699223246942088316499747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082E0AtanShifted.hi) = N3.frac (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (70660115201947168605820316033337845043375123683565541146493172879202537744135823145763660785387534345737243692034456315143644707935807204127999361596299635902095902941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082E0AtanShifted.lo) = N3.frac (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082E0AtanPositive.lo = N3.frac (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b34592c07e1e3b9
  have hBridge46 : q11EdgeS004G014082E0AtanPositive.hi = N3.frac (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf700415cca24340
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082E0AtanShifted.hi) = q11EdgeS004G014082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082E0AtanShifted.lo) = q11EdgeS004G014082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082E0AtanValue_exact : atanI q11EdgeS004G014082E0AtanArgument = q11EdgeS004G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082E0AtanArgument q11EdgeS004G014082E0AtanMagnitude q11EdgeS004G014082E0AtanPositive q11EdgeS004G014082E0AtanValue
    q11EdgeS004G014082E0AtanMagnitude_exact q11EdgeS004G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0AtanArgument = N3.frac (11941334343497851797041) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (11941334343497851797041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11941334343497851797041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082E0AtanPositive.lo = N3.frac (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b34592c07e1e3b9
  have hBridge10 : q11EdgeS004G014082E0AtanPositive.hi = N3.frac (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf700415cca24340
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1373510963108 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195726684510396006299532804433514921019617066390628052036074398152378967642139919819327601181530175725759632673079669638801155839549504131871923707317645503177601056768 rfl
  have hInt13 : (274471237020720155146170208654044095957941656674356104913834196343316094600794360965037375963799043153434107917071559992076161622570820820344253098305838696188691433693 : Int) * 1099511627776 < ((1373510963108 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23990758378641290673254769341536916859204188822408862792754860045003641694010615115546130712993255275637873752488707436707366136190403386287202820682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G014082E0AtanPositive.lo) = N3.frac (1373510963108) 1099511627776 := root129_rdn_cert (1373510963108 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1373510963110 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195846200429696605530330643506705687927952257179749614893348309452793252368063894102204813140532618520850700759251969276751787390787018481648021332381535917718963748863 rfl
  have hInt17 : (274471237020920095695460265438459074543831789532529521344708908073242463871535082599959454437206780976736927181313411274891258293894101093923490045811485539965707663139 : Int) * 1099511627776 ≤ (1373510963110 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23871242459340691442456930268346149950868998033287299935480948744589356968086640832668918753990812480546805666316407798756734584952889036511105195618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G014082E0AtanPositive.hi) = N3.frac (1373510963110) 1099511627776 := root129_rup_cert (1373510963110 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082E0AtanValue.lo = N3.frac (343377740777) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G014082E0AtanValue.hi = N3.frac (686755481555) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1373510963108 : Int) * 274877906944 = (343377740777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082E0AtanPositive.lo) = q11EdgeS004G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1373510963110 : Int) * 549755813888 = (686755481555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082E0AtanPositive.hi) = q11EdgeS004G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082E0 : EV := ⟨⟨((33008447953 : Rat) / 68719476736), ((66016895907 : Rat) / 137438953472)⟩, ⟨((1779492036845 : Rat) / 2199023255552), ((889746018425 : Rat) / 1099511627776)⟩, ⟨((343377740777 : Rat) / 274877906944), ((686755481555 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082E0AtU_exact : edge q11EdgeS004G014082E0U q11EdgeS004G014082Y = q11EdgeS004G014082E0 := by
  refine q11Edge082_exact q11EdgeS004G014082E0U q11EdgeS004G014082Y q11EdgeS004G014082E0LogArgument q11EdgeS004G014082E0AtanArgument q11EdgeS004G014082E0LogValue q11EdgeS004G014082E0AtanValue q11EdgeS004G014082E0
    q11EdgeS004G014082E0LogArgument_exact q11EdgeS004G014082E0AtanArgument_exact q11EdgeS004G014082E0LogValue_exact q11EdgeS004G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E0U = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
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
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (11941334343497851797041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11941334343497851797041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082E0LogValue.lo = N3.frac (1779492036845) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082E0LogValue.hi = N3.frac (889746018425) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1779492036845 : Int) * (2199023255552 : Int) = (1779492036845 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) = N3.frac (1779492036845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (889746018425 : Int) * (1099511627776 : Int) = (889746018425 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) = N3.frac (889746018425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082E0AtanValue.lo = N3.frac (343377740777) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G014082E0AtanValue.hi = N3.frac (686755481555) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1779492036845 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-419531218707 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-419531218707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11941334343497851797041 : Int) * (-419531218707 : Int) * (12322518988333324222053839011840000 : Int) = (-5009762550115407525649080746445987 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-5009762550115407525649080746445987) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (343377740777 : Int) * (2406741989908852387119890432 : Int) = (2134514396892075769304765625 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.lo) = N3.frac (2134514396892075769304765625) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5009762550115407525649080746445987 : Int) * 2406741989908852387119890432 + (2134514396892075769304765625 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (5918951161972020413191319253554013 : Int) * 12322518988333324222053839011840000 * 2406741989908852387119890432 := rfl
  have hBridge57 : ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.lo)) = N3.frac (5918951161972020413191319253554013) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((889746018425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-209765609351 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-209765609351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11941334343497851797041 : Int) * (-209765609351 : Int) * (6161259494166662111026919505920000 : Int) = (-2504881275027850426965795743730391 : Int) * 5603632866192731045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2504881275027850426965795743730391) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (370267998447515751864598528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (686755481555 : Int) * (370267998447515751864598528 : Int) = (328386830291566751293359375 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.hi) = N3.frac (328386830291566751293359375) (370267998447515751864598528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (370267998447515751864598528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2504881275027850426965795743730391 : Int) * 370267998447515751864598528 + (328386830291566751293359375 : Int) * 6161259494166662111026919505920000) * (6161259494166662111026919505920000 : Int) = (2959475581023820314555704256269609 : Int) * 6161259494166662111026919505920000 * 370267998447515751864598528 := rfl
  have hBridge77 : ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.hi)) = N3.frac (2959475581023820314555704256269609) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (528135167248 : Int) * 12322518988333324222053839011840000 ≤ (5918951161972020413191319253554013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6426845889273778809476654550745088 rfl
  have hInt80 : (5918951161972020413191319253554013 : Int) * 1099511627776 < ((528135167248 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5895673099059545412577184461094911 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.lo))) = N3.frac (528135167248) 1099511627776 := root129_rdn_cert (528135167248 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6161259494166662111026919505920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((528135167256 : Int)-1) * 6161259494166662111026919505920000 < (2959475581023820314555704256269609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657259835005219970568082459459583 rfl
  have hInt84 : (2959475581023820314555704256269609 : Int) * 1099511627776 ≤ (528135167256 : Int) * 6161259494166662111026919505920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4503999659161442140458837046460416 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.hi))) = N3.frac (528135167256) 1099511627776 := root129_rup_cert (528135167256 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082E0.g.lo = N3.frac (33008447953) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (528135167248 : Int) * 68719476736 = (33008447953 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.lo))) = q11EdgeS004G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082E0.g.hi = N3.frac (66016895907) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (528135167256 : Int) * 137438953472 = (66016895907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E0AtanValue.hi))) = q11EdgeS004G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082E0.l.lo = N3.frac (1779492036845) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1779492036845 : Int) * 2199023255552 = (1779492036845 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.lo) = q11EdgeS004G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082E0.l.hi = N3.frac (889746018425) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (889746018425 : Int) * 1099511627776 = (889746018425 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E0LogValue.hi) = q11EdgeS004G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082E0.a.lo = N3.frac (343377740777) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (343377740777 : Int) * 274877906944 = (343377740777 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G014082E0AtanValue.lo = q11EdgeS004G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082E0.a.hi = N3.frac (686755481555) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (686755481555 : Int) * 549755813888 = (686755481555 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082E0AtanValue.hi = q11EdgeS004G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082E0_exact : edge (q11EdgeS004G014082X) q11EdgeS004G014082Y = q11EdgeS004G014082E0 := by
  rw [q11EdgeS004G014082E0U_exact]
  exact q11EdgeS004G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
