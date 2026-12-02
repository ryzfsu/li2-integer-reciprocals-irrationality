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
def q11EdgeS004G014082E2U : Rat := ((734068611112389707041 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082E2LogArgument : Rat := ((16366412293826977198711699026350761804975681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082E2AtanArgument : Rat := ((734068611112389707041 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082E2U_exact : q11EdgeS004G014082X - 2 = q11EdgeS004G014082E2U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 1 - (2 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (734068611112389707041 : Int) * 5603632866192731045000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082X - (2 : Rat)) = N3.frac (734068611112389707041) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082E2U = N3.frac (734068611112389707041) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (734068611112389707041 : Int) * 5603632866192731045000 = (734068611112389707041 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - (2 : Rat)) = q11EdgeS004G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082E2LogArgument_exact : q11EdgeS004G014082E2U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082E2LogArgument := by
  have hBridge1 : q11EdgeS004G014082E2U = N3.frac (734068611112389707041) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (734068611112389707041 : Int) * (734068611112389707041 : Int) * (31400701299075361992158195195706792025000000 : Int) = (538856725820472833289199026350761804975681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082E2U * q11EdgeS004G014082E2U) = N3.frac (538856725820472833289199026350761804975681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2U ^ 2) = (q11EdgeS004G014082E2U * q11EdgeS004G014082E2U) := pow_two q11EdgeS004G014082E2U
  have hBridge8 : (q11EdgeS004G014082E2U ^ 2) = N3.frac (538856725820472833289199026350761804975681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((538856725820472833289199026350761804975681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082E2U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082E2LogArgument = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 = (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082E2U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082E2AtanArgument_exact : q11EdgeS004G014082E2U / q11EdgeS004G014082Y = q11EdgeS004G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G014082E2U = N3.frac (734068611112389707041) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (734068611112389707041 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (734068611112389707041 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082E2U / q11EdgeS004G014082Y) = N3.frac (734068611112389707041) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082E2AtanArgument = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (734068611112389707041 : Int) * 3978386050650000000000 = (734068611112389707041 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082E2U / q11EdgeS004G014082Y) = q11EdgeS004G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082E2LogK : Int := -1
def q11EdgeS004G014082E2LogDown : Rat := ((71634787909 : Rat) / 68719476736)
def q11EdgeS004G014082E2LogUp : Rat := ((1146156606545 : Rat) / 1099511627776)
def q11EdgeS004G014082E2LogY : Rat := ((2915311173 : Rat) / 140354264645)
theorem q11EdgeS004G014082E2LogK_exact : logRed q11EdgeS004G014082E2LogArgument = q11EdgeS004G014082E2LogK := by
  have hBridge1 : q11EdgeS004G014082E2LogArgument = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6303983156029902463391149713312119436985279 : Int) * 16366412293826977198711699026350761804975681 + (3285709654770165120900293683770997699791062 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082E2LogArgument.num = (16366412293826977198711699026350761804975681 : Int) ∧ q11EdgeS004G014082E2LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-6303983156029902463391149713312119436985279) (3285709654770165120900293683770997699791062) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16366412293826977198711699026350761804975681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16366412293826977198711699026350761804975681 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16366412293826977198711699026350761804975681 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16366412293826977198711699026350761804975681 : Int) * 2 * (15700350649537680996079097597853396012500000 : Int) = (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G014082E2LogArgument / pow2z (-1 : Int)) = N3.frac (16366412293826977198711699026350761804975681) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (15700350649537680996079097597853396012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15700350649537680996079097597853396012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (16366412293826977198711699026350761804975681 : Int) * 3 ≤ (4 : Int) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13702165716669792388181293312361298635072957 rfl
  have hBridge43 : (q11EdgeS004G014082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (15700350649537680996079097597853396012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15700350649537680996079097597853396012499999 rfl
  have hInt46 : (2 : Int) * 15700350649537680996079097597853396012500000 ≤ (16366412293826977198711699026350761804975681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17698535582405569603976901883345493389927043 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16366412293826977198711699026350761804975681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G014082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G014082E2LogDown_exact : rdn (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK) = q11EdgeS004G014082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G014082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G014082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G014082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G014082E2LogArgument = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := rfl
  have hInt11 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16366412293826977198711699026350761804975681 : Int) * 2 * (15700350649537680996079097597853396012500000 : Int) = (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK) = N3.frac (16366412293826977198711699026350761804975681) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (15700350649537680996079097597853396012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1146156606544 : Int) * 15700350649537680996079097597853396012500000 ≤ (16366412293826977198711699026350761804975681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13843023331920534432090076833277866604115456 rfl
  have hInt19 : (16366412293826977198711699026350761804975681 : Int) * 1099511627776 < ((1146156606544 : Int)+1) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857327317617146563989020764575529408384543 rfl
  have hBridge20 : (rdn (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK)) = N3.frac (1146156606544) 1099511627776 := root129_rdn_cert (1146156606544 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G014082E2LogDown = N3.frac (71634787909) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1146156606544 : Int) * 68719476736 = (71634787909 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK)) = q11EdgeS004G014082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G014082E2LogUp_exact : rup (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK) = q11EdgeS004G014082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G014082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G014082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G014082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G014082E2LogArgument = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := rfl
  have hInt18 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16366412293826977198711699026350761804975681 : Int) * 2 * (15700350649537680996079097597853396012500000 : Int) = (16366412293826977198711699026350761804975681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK) = N3.frac (16366412293826977198711699026350761804975681) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (15700350649537680996079097597853396012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1146156606545 : Int)-1) * 15700350649537680996079097597853396012500000 < (16366412293826977198711699026350761804975681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13843023331920534432090076833277866604115455 rfl
  have hInt26 : (16366412293826977198711699026350761804975681 : Int) * 1099511627776 ≤ (1146156606545 : Int) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1857327317617146563989020764575529408384544 rfl
  have hBridge27 : (rup (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK)) = N3.frac (1146156606545) 1099511627776 := root129_rup_cert (1146156606545 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G014082E2LogUp = N3.frac (1146156606545) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1146156606545 : Int) * 1099511627776 = (1146156606545 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G014082E2LogArgument / pow2z q11EdgeS004G014082E2LogK)) = q11EdgeS004G014082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G014082E2LogY_exact : logCoordinate q11EdgeS004G014082E2LogDown = q11EdgeS004G014082E2LogY := by
  have hBridge1 : q11EdgeS004G014082E2LogDown = N3.frac (71634787909) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((71634787909 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2915311173 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082E2LogDown - (1 : Rat)) = N3.frac (2915311173) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((71634787909 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (140354264645 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082E2LogDown + (1 : Rat)) = N3.frac (140354264645) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2915311173 : Int) * 68719476736 * (140354264645 : Int) = (2915311173 : Int) * 68719476736 * (140354264645 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082E2LogDown - (1 : Rat)) / (q11EdgeS004G014082E2LogDown + (1 : Rat))) = N3.frac (2915311173) (140354264645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082E2LogDown = ((q11EdgeS004G014082E2LogDown - (1 : Rat)) / (q11EdgeS004G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082E2LogDown = N3.frac (2915311173) (140354264645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt23 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2915311173 : Int) * 140354264645 = (2915311173 : Int) * 140354264645 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082E2LogDown = q11EdgeS004G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082E2LogH0 : Rat := ((32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124 : Rat) / 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875)
def q11EdgeS004G014082E2LogH1 : Rat := ((1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243 : Rat) / 4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625)
def q11EdgeS004G014082E2LogH2 : Rat := ((16823262467455098571656140874270069277765095764257343815078724940064 : Rat) / 84090389490288431782239943522472906800102913096335417746336330171875)
def q11EdgeS004G014082E2LogH3 : Rat := ((610018291927186241987532013401447542989909441 : Rat) / 4268695121482696575141362082885688273672806875)
def q11EdgeS004G014082E2LogH4 : Rat := ((216769006997544434459636 : Rat) / 1950232640799831000626475)
def q11EdgeS004G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082E2LogP1 : Rat := ((8499039235418635929 : Rat) / 19699319604038696976025)
def q11EdgeS004G014082E2LogP2 : Rat := ((72233667925185391596678604671049693041 : Rat) / 388063192862063325012851098444153479424800625)
def q11EdgeS004G014082E2LogP3 : Rat := ((613916777814351296505948245692609950771054091286383870089 : Rat) / 7644580862753493798385449411133900618191173917848674340576030015625)
def q11EdgeS004G014082E2LogP4 : Rat := ((5217702781925956835686170095566033819016053239325932628972480058420323827681 : Rat) / 150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625)
def q11EdgeS004G014082E2LogP5 : Rat := ((44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649 : Rat) / 2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625)
def q11EdgeS004G014082E2LogP6 : Rat := ((376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921 : Rat) / 58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625)
theorem q11EdgeS004G014082E2LogH6_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 6 0 = q11EdgeS004G014082E2LogH6 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082E2LogH5_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 5 1 = q11EdgeS004G014082E2LogH5 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19699319604038696976025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH6)) = q11EdgeS004G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 5 0 q11EdgeS004G014082E2LogH6 q11EdgeS004G014082E2LogH5 q11EdgeS004G014082E2LogH6_exact hBridge32
theorem q11EdgeS004G014082E2LogH4_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 4 2 = q11EdgeS004G014082E2LogH4 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH4 = N3.frac (216769006997544434459636) (1950232640799831000626475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216692515644425666736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (1 : Int) * (216692515644425666736275 : Int) = (8499039235418635929 : Int) * 19699319604038696976025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH5) = N3.frac (8499039235418635929) (216692515644425666736275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216692515644425666736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1950232640799831000626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216692515644425666736275 + (8499039235418635929 : Int) * 9) * (1950232640799831000626475 : Int) = (216769006997544434459636 : Int) * 9 * 216692515644425666736275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH5)) = N3.frac (216769006997544434459636) (1950232640799831000626475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1950232640799831000626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1950232640799831000626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216769006997544434459636 : Int) * 1950232640799831000626475 = (216769006997544434459636 : Int) * 1950232640799831000626475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH5)) = q11EdgeS004G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 4 1 q11EdgeS004G014082E2LogH5 q11EdgeS004G014082E2LogH4 q11EdgeS004G014082E2LogH5_exact hBridge32
theorem q11EdgeS004G014082E2LogH3_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 3 3 = q11EdgeS004G014082E2LogH3 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH3 = N3.frac (610018291927186241987532013401447542989909441) (4268695121482696575141362082885688273672806875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH4 = N3.frac (216769006997544434459636) (1950232640799831000626475) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1950232640799831000626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (216769006997544434459636 : Int) * (4268695121482696575141362082885688273672806875 : Int) = (204703143943874110194572989206361036651316 : Int) * 19699319604038696976025 * 1950232640799831000626475 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH4) = N3.frac (204703143943874110194572989206361036651316) (4268695121482696575141362082885688273672806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4268695121482696575141362082885688273672806875 + (204703143943874110194572989206361036651316 : Int) * 7) * (4268695121482696575141362082885688273672806875 : Int) = (610018291927186241987532013401447542989909441 : Int) * 7 * 4268695121482696575141362082885688273672806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH4)) = N3.frac (610018291927186241987532013401447542989909441) (4268695121482696575141362082885688273672806875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (610018291927186241987532013401447542989909441 : Int) * 4268695121482696575141362082885688273672806875 = (610018291927186241987532013401447542989909441 : Int) * 4268695121482696575141362082885688273672806875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH4)) = q11EdgeS004G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 3 2 q11EdgeS004G014082E2LogH4 q11EdgeS004G014082E2LogH3 q11EdgeS004G014082E2LogH4_exact hBridge32
theorem q11EdgeS004G014082E2LogH2_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 2 4 = q11EdgeS004G014082E2LogH2 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH2 = N3.frac (16823262467455098571656140874270069277765095764257343815078724940064) (84090389490288431782239943522472906800102913096335417746336330171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH3 = N3.frac (610018291927186241987532013401447542989909441) (4268695121482696575141362082885688273672806875) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4268695121482696575141362082885688273672806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (610018291927186241987532013401447542989909441 : Int) * (84090389490288431782239943522472906800102913096335417746336330171875 : Int) = (5184569397412215208152169775487917744513144990260265811458905689 : Int) * 19699319604038696976025 * 4268695121482696575141362082885688273672806875 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH3) = N3.frac (5184569397412215208152169775487917744513144990260265811458905689) (84090389490288431782239943522472906800102913096335417746336330171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84090389490288431782239943522472906800102913096335417746336330171875 + (5184569397412215208152169775487917744513144990260265811458905689 : Int) * 5) * (84090389490288431782239943522472906800102913096335417746336330171875 : Int) = (16823262467455098571656140874270069277765095764257343815078724940064 : Int) * 5 * 84090389490288431782239943522472906800102913096335417746336330171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH3)) = N3.frac (16823262467455098571656140874270069277765095764257343815078724940064) (84090389490288431782239943522472906800102913096335417746336330171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16823262467455098571656140874270069277765095764257343815078724940064 : Int) * 84090389490288431782239943522472906800102913096335417746336330171875 = (16823262467455098571656140874270069277765095764257343815078724940064 : Int) * 84090389490288431782239943522472906800102913096335417746336330171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH3)) = q11EdgeS004G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 2 3 q11EdgeS004G014082E2LogH3 q11EdgeS004G014082E2LogH2 q11EdgeS004G014082E2LogH3_exact hBridge32
theorem q11EdgeS004G014082E2LogH1_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 1 5 = q11EdgeS004G014082E2LogH1 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH1 = N3.frac (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243) (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH2 = N3.frac (16823262467455098571656140874270069277765095764257343815078724940064) (84090389490288431782239943522472906800102913096335417746336330171875) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84090389490288431782239943522472906800102913096335417746336330171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (16823262467455098571656140874270069277765095764257343815078724940064 : Int) * (1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875 : Int) = (142981567778646615473171897675440362381348584662947025630282506002474845634459161959456 : Int) * 19699319604038696976025 * 84090389490288431782239943522472906800102913096335417746336330171875 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH2) = N3.frac (142981567778646615473171897675440362381348584662947025630282506002474845634459161959456) (1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875 + (142981567778646615473171897675440362381348584662947025630282506002474845634459161959456 : Int) * 3) * (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 : Int) = (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243 : Int) * 3 * 1656523458197288515608334581879115534601418713299304277265554318308122213437747531004296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH2)) = N3.frac (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243) (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243 : Int) * 4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 = (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243 : Int) * 4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH2)) = q11EdgeS004G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 1 4 q11EdgeS004G014082E2LogH2 q11EdgeS004G014082E2LogH1 q11EdgeS004G014082E2LogH2_exact hBridge32
theorem q11EdgeS004G014082E2LogH0_exact : hsum (q11EdgeS004G014082E2LogY ^ 2) 0 6 = q11EdgeS004G014082E2LogH0 := by
  have hBridge1 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt2 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge6 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge8 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082E2LogH0 = N3.frac (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124) (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082E2LogH1 = N3.frac (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243) (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625) := rfl
  have hInt19 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8499039235418635929 : Int) * (1656952402900624455454754097572141855688562759053293118342445165826129637974650908490175243 : Int) * (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) = (4694167827824531620469183352044023991195491026743251691353006051766317817823361613384781887936379201742035249 : Int) * 19699319604038696976025 * 4969570374591865546825003745637346603804256139897912831796662954924366640313242593012890625 := rfl
  have hBridge23 : ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH1) = N3.frac (4694167827824531620469183352044023991195491026743251691353006051766317817823361613384781887936379201742035249) (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 + (4694167827824531620469183352044023991195491026743251691353006051766317817823361613384781887936379201742035249 : Int) * 1) * (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) = (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124 : Int) * 1 * 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH1)) = N3.frac (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124) (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124 : Int) * 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 = (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124 : Int) * 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082E2LogY ^ 2) * q11EdgeS004G014082E2LogH1)) = q11EdgeS004G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 0 5 q11EdgeS004G014082E2LogH1 q11EdgeS004G014082E2LogH0 q11EdgeS004G014082E2LogH1_exact hBridge32
theorem q11EdgeS004G014082E2LogP0_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082E2LogP0 := by
  have hBridge1 : q11EdgeS004G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082E2LogP1_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082E2LogP1 := by
  have hBridge1 : q11EdgeS004G014082E2LogP1 = N3.frac (8499039235418635929) (19699319604038696976025) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8499039235418635929 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 1 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP0 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8499039235418635929 : Int) * 19699319604038696976025 = (8499039235418635929 : Int) * 19699319604038696976025 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP0 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 0 q11EdgeS004G014082E2LogP0 q11EdgeS004G014082E2LogP1 q11EdgeS004G014082E2LogP0_exact hBridge19
theorem q11EdgeS004G014082E2LogP2_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082E2LogP2 := by
  have hBridge1 : q11EdgeS004G014082E2LogP2 = N3.frac (72233667925185391596678604671049693041) (388063192862063325012851098444153479424800625) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP1 = N3.frac (8499039235418635929) (19699319604038696976025) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388063192862063325012851098444153479424800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8499039235418635929 : Int) * (8499039235418635929 : Int) * (388063192862063325012851098444153479424800625 : Int) = (72233667925185391596678604671049693041 : Int) * 19699319604038696976025 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP1 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (72233667925185391596678604671049693041) (388063192862063325012851098444153479424800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388063192862063325012851098444153479424800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388063192862063325012851098444153479424800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72233667925185391596678604671049693041 : Int) * 388063192862063325012851098444153479424800625 = (72233667925185391596678604671049693041 : Int) * 388063192862063325012851098444153479424800625 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP1 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 1 q11EdgeS004G014082E2LogP1 q11EdgeS004G014082E2LogP2 q11EdgeS004G014082E2LogP1_exact hBridge19
theorem q11EdgeS004G014082E2LogP3_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082E2LogP3 := by
  have hBridge1 : q11EdgeS004G014082E2LogP3 = N3.frac (613916777814351296505948245692609950771054091286383870089) (7644580862753493798385449411133900618191173917848674340576030015625) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP2 = N3.frac (72233667925185391596678604671049693041) (388063192862063325012851098444153479424800625) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (388063192862063325012851098444153479424800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7644580862753493798385449411133900618191173917848674340576030015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72233667925185391596678604671049693041 : Int) * (8499039235418635929 : Int) * (7644580862753493798385449411133900618191173917848674340576030015625 : Int) = (613916777814351296505948245692609950771054091286383870089 : Int) * 388063192862063325012851098444153479424800625 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP2 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (613916777814351296505948245692609950771054091286383870089) (7644580862753493798385449411133900618191173917848674340576030015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7644580862753493798385449411133900618191173917848674340576030015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7644580862753493798385449411133900618191173917848674340576030015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613916777814351296505948245692609950771054091286383870089 : Int) * 7644580862753493798385449411133900618191173917848674340576030015625 = (613916777814351296505948245692609950771054091286383870089 : Int) * 7644580862753493798385449411133900618191173917848674340576030015625 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP2 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 2 q11EdgeS004G014082E2LogP2 q11EdgeS004G014082E2LogP3 q11EdgeS004G014082E2LogP2_exact hBridge19
theorem q11EdgeS004G014082E2LogP4_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082E2LogP4 := by
  have hBridge1 : q11EdgeS004G014082E2LogP4 = N3.frac (5217702781925956835686170095566033819016053239325932628972480058420323827681) (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP3 = N3.frac (613916777814351296505948245692609950771054091286383870089) (7644580862753493798385449411133900618191173917848674340576030015625) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (7644580862753493798385449411133900618191173917848674340576030015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613916777814351296505948245692609950771054091286383870089 : Int) * (8499039235418635929 : Int) * (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 : Int) = (5217702781925956835686170095566033819016053239325932628972480058420323827681 : Int) * 7644580862753493798385449411133900618191173917848674340576030015625 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP3 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (5217702781925956835686170095566033819016053239325932628972480058420323827681) (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5217702781925956835686170095566033819016053239325932628972480058420323827681 : Int) * 150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 = (5217702781925956835686170095566033819016053239325932628972480058420323827681 : Int) * 150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP3 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 3 q11EdgeS004G014082E2LogP3 q11EdgeS004G014082E2LogP4 q11EdgeS004G014082E2LogP3_exact hBridge19
theorem q11EdgeS004G014082E2LogP5_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082E2LogP5 := by
  have hBridge1 : q11EdgeS004G014082E2LogP5 = N3.frac (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649) (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP4 = N3.frac (5217702781925956835686170095566033819016053239325932628972480058420323827681) (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5217702781925956835686170095566033819016053239325932628972480058420323827681 : Int) * (8499039235418635929 : Int) * (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 : Int) = (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649 : Int) * 150593041654298955964394052898101412236492610299936752478686756209829292130704321000390625 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP4 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649) (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649 : Int) * 2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 = (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649 : Int) * 2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP4 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 4 q11EdgeS004G014082E2LogP4 q11EdgeS004G014082E2LogP5 q11EdgeS004G014082E2LogP4_exact hBridge19
theorem q11EdgeS004G014082E2LogP6_exact : (q11EdgeS004G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082E2LogP6 := by
  have hBridge1 : q11EdgeS004G014082E2LogP6 = N3.frac (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921) (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625) := rfl
  have hBridge2 : q11EdgeS004G014082E2LogP5 = N3.frac (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649) (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625) := rfl
  have hBridge3 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hInt4 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge8 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge10 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge9.trans hBridge8
  have hInt11 : (2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44345460662341673862770665138220801131563630924549149680362476891690730837556964602117071350649 : Int) * (8499039235418635929 : Int) * (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 : Int) = (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921 : Int) * 2966580457692347509428548725273718851869074774400010584234355929349143012692363344997428516996428520031259765625 * 19699319604038696976025 := rfl
  have hBridge15 : (q11EdgeS004G014082E2LogP5 * (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921) (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921 : Int) * 58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 = (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921 : Int) * 58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 := rfl
  have hBridge19 : (q11EdgeS004G014082E2LogP5 * (q11EdgeS004G014082E2LogY ^ 2)) = q11EdgeS004G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2LogY ^ 2) 5 q11EdgeS004G014082E2LogP5 q11EdgeS004G014082E2LogP6 q11EdgeS004G014082E2LogP5_exact hBridge19
def q11EdgeS004G014082E2LogPositive : QI := ⟨((-716440702599 : Rat) / 1099511627776), ((-716440702597 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082E2LogPositive_exact : logPos q11EdgeS004G014082E2LogArgument q11EdgeS004G014082E2LogK = q11EdgeS004G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082E2LogArgument q11EdgeS004G014082E2LogK q11EdgeS004G014082E2LogDown q11EdgeS004G014082E2LogUp q11EdgeS004G014082E2LogY q11EdgeS004G014082E2LogH0 q11EdgeS004G014082E2LogP6 q11EdgeS004G014082E2LogPositive
    q11EdgeS004G014082E2LogDown_exact q11EdgeS004G014082E2LogUp_exact q11EdgeS004G014082E2LogY_exact q11EdgeS004G014082E2LogH0_exact q11EdgeS004G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2LogDown = N3.frac (71634787909) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G014082E2LogUp = N3.frac (1146156606545) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082E2LogY = N3.frac (2915311173) (140354264645) := rfl
  have hBridge7 : q11EdgeS004G014082E2LogH0 = N3.frac (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124) (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875) := rfl
  have hBridge8 : q11EdgeS004G014082E2LogP6 = N3.frac (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921) (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (71634787909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71634787908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (140354264645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140354264644 rfl
  have hInt15 : (0 : Int) * 140354264645 ≤ (2915311173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2915311173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2915311173 : Int) * (32637079202443647135334505161362951394551018009426859678269268228892339457433820156585098468848650099545599457124 : Int) * (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) = (95147241652969893396510125989347580108790514121406343346361582970223758634365573810565147091539662081172848320336331646452 : Int) * 140354264645 * 32632385034615822603714035978010907370559822518400116426577915222840573139615996794971713686960713720343857421875 := rfl
  have hBridge21 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0) = N3.frac (95147241652969893396510125989347580108790514121406343346361582970223758634365573810565147091539662081172848320336331646452) (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (95147241652969893396510125989347580108790514121406343346361582970223758634365573810565147091539662081172848320336331646452 : Int) * (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) = (190294483305939786793020251978695160217581028242812686692723165940447517268731147621130294183079324162345696640672663292904 : Int) * 1 * 4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) = N3.frac (190294483305939786793020251978695160217581028242812686692723165940447517268731147621130294183079324162345696640672663292904) (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8202249409421880283461788307066657848843577087833369786013332947753716449149976799993603329389308226879511663671301226346128035004782579345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2915311173 : Int) * (376893810081955576256574250769741302824378674615638939674000162306858965444515035185768761439087689245153228867921 : Int) * (8202249409421880283461788307066657848843577087833369786013332947753716449149976799993603329389308226879511663671301226346128035004782579345703125 : Int) = (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 140354264645 * 58439616567176951586113939039452105056081298154653373952799230582679075024909634444215311569518345837645364293243283703900937744140625 := rfl
  have hBridge31 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) = N3.frac (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333) (8202249409421880283461788307066657848843577087833369786013332947753716449149976799993603329389308226879511663671301226346128035004782579345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (140354264645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2915311173 : Int) * (2915311173 : Int) * (19699319604038696976025 : Int) = (8499039235418635929 : Int) * 140354264645 * 140354264645 := rfl
  have hBridge36 : (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) = N3.frac (8499039235418635929) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082E2LogY ^ 2) = (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogY) := pow_two q11EdgeS004G014082E2LogY
  have hBridge38 : (q11EdgeS004G014082E2LogY ^ 2) = N3.frac (8499039235418635929) (19699319604038696976025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19699319604038696976025 - (8499039235418635929 : Int) * 1) * (19699319604038696976025 : Int) = (19690820564803278340096 : Int) * 1 * 19699319604038696976025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2)) = N3.frac (19690820564803278340096) (19699319604038696976025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8202249409421880283461788307066657848843577087833369786013332947753716449149976799993603329389308226879511663671301226346128035004782579345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19699319604038696976025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8198710645599038711778884052532302566901551796920861579808534823504474361732279719789911118346883365426087341525465023751037765078220800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19690820564803278340096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 19699319604038696976025 * (8198710645599038711778884052532302566901551796920861579808534823504474361732279719789911118346883365426087341525465023751037765078220800000000000 : Int) = (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 8202249409421880283461788307066657848843577087833369786013332947753716449149976799993603329389308226879511663671301226346128035004782579345703125 * (19690820564803278340096 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))) = N3.frac (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333) (8198710645599038711778884052532302566901551796920861579808534823504474361732279719789911118346883365426087341525465023751037765078220800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8198710645599038711778884052532302566901551796920861579808534823504474361732279719789911118346883365426087341525465023751037765078220800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * (4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 : Int) = (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 1 * 8198710645599038711778884052532302566901551796920861579808534823504474361732279719789911118346883365426087341525465023751037765078220800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2)))) = N3.frac (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333) (4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G014082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G014082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G014082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G014082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1146156606545 : Int) * 68719476736 - (71634787909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1146156606544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (71634787909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1146156606544 : Int) = (1 : Int) * 1099511627776 * (71634787909 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) / q11EdgeS004G014082E2LogDown) = N3.frac (1) (1146156606544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((190294483305939786793020251978695160217581028242812686692723165940447517268731147621130294183079324162345696640672663292904 : Int) * 4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 - (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375) * (45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000 : Int) = (1873527262624606646892513651810255784405133677849999612071336604158275632073262177953704371362919537902852263057049594098690550817959278729344729 : Int) * 4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 * 4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) = N3.frac (1873527262624606646892513651810255784405133677849999612071336604158275632073262177953704371362919537902852263057049594098690550817959278729344729) (45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1873527262624606646892513651810255784405133677849999612071336604158275632073262177953704371362919537902852263057049594098690550817959278729344729 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000) * (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Int) = (-286938429322326152343084221641947561122184714191681851886726217185459158845847906961600355813837907062306743432728748162481432216957969252298327593350383 : Int) * 45092908550794712914783862288927664117958534883064738688946941529274608989527538458844511150907858509843480378390057630630707707930214400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogK : Rat) * L2.hi)) = N3.frac (-286938429322326152343084221641947561122184714191681851886726217185459158845847906961600355813837907062306743432728748162481432216957969252298327593350383) (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((190294483305939786793020251978695160217581028242812686692723165940447517268731147621130294183079324162345696640672663292904 : Int) * 4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 + (1098762735566465137150444427973130670443487606889903681365485650776999396495615593643559800817743899383147144215676232581333 : Int) * 4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375) * (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) = (374705452524921329383337286398543603484488691053081697364218666301970702612660572454159671617164616192602115735007991977023957598140831169226811 : Int) * 4580094405146006651626052765558794293784134411551760322934728424898939951081142147836931708108852699223224284989991162109375 * 4099355322799519355889442026266151283450775898460430789904267411752237180866139859894955559173441682713043670762732511875518882539110400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) = N3.frac (374705452524921329383337286398543603484488691053081697364218666301970702612660572454159671617164616192602115735007991977023957598140831169226811) (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1146156606544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((374705452524921329383337286398543603484488691053081697364218666301970702612660572454159671617164616192602115735007991977023957598140831169226811 : Int) * 1146156606544 + (1 : Int) * 9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000) * (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) = (374705452532789871656415155468036548224346841715879406716731872381264725543693588132144209764079343723527291875506021140105955889576351169226811 : Int) * 9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 * 1146156606544 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) / q11EdgeS004G014082E2LogDown)) = N3.frac (374705452532789871656415155468036548224346841715879406716731872381264725543693588132144209764079343723527291875506021140105955889576351169226811) (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((374705452532789871656415155468036548224346841715879406716731872381264725543693588132144209764079343723527291875506021140105955889576351169226811 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000) * (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Int) = (-286938429321941946176730168574753013567190725978612270972368001437108448549615946959292823719628876601626775586328471110609530761798667155155553826671377 : Int) * 9018581710158942582956772457785532823591706976612947737789388305854921797905507691768902230181571701968696075678011526126141541586042880000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) / q11EdgeS004G014082E2LogDown)) + ((q11EdgeS004G014082E2LogK : Rat) * L2.lo)) = N3.frac (-286938429321941946176730168574753013567190725978612270972368001437108448549615946959292823719628876601626775586328471110609530761798667155155553826671377) (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-716440702599 : Int) * 440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 ≤ (-286938429322326152343084221641947561122184714191681851886726217185459158845847906961600355813837907062306743432728748162481432216957969252298327593350383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60863585064978941768590125351071763324493452043114946886601925411665686962128096223604879941592991785019917730965416269700547335452198672823794156961792 rfl
  have hInt114 : (-286938429322326152343084221641947561122184714191681851886726217185459158845847906961600355813837907062306743432728748162481432216957969252298327593350383 : Int) * 1099511627776 < ((-716440702599 : Int)+1) * 440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379496850001375676539846029814237456577445365174314141872645550460156666451226771538548549266491563975170320339249990279427457624803801327176205843038207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogK : Rat) * L2.hi))) = N3.frac (-716440702599) 1099511627776 := root129_rdn_cert (-716440702599 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-716440702597 : Int)-1) * 440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 < (-286938429321941946176730168574753013567190725978612270972368001437108448549615946959292823719628876601626775586328471110609530761798667155155553826671377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42942297368145854506316458049043401468847063521830105955441914675648834960852557510584715754507046615739443021802766519039864592777861549768510902632447 rfl
  have hInt118 : (-286938429321941946176730168574753013567190725978612270972368001437108448549615946959292823719628876601626775586328471110609530761798667155155553826671377 : Int) * 1099511627776 ≤ (-716440702597 : Int) * 440360435066354618308436155165309219901938817217429088759247475871822353413354867762153429208084555760190238070215406549128004960256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397418137698208763802119697116265818433091753695598982803805561196173518452502310251568713453577509144450795048412640030088140367478138450231489097367552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) / q11EdgeS004G014082E2LogDown)) + ((q11EdgeS004G014082E2LogK : Rat) * L2.lo))) = N3.frac (-716440702597) 1099511627776 := root129_rup_cert (-716440702597 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082E2LogPositive.lo = N3.frac (-716440702599) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G014082E2LogPositive.hi = N3.frac (-716440702597) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-716440702599 : Int) * 1099511627776 = (-716440702599 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogK : Rat) * L2.hi))) = q11EdgeS004G014082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-716440702597 : Int) * 1099511627776 = (-716440702597 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082E2LogY * q11EdgeS004G014082E2LogP6) / ((1 : Rat) - (q11EdgeS004G014082E2LogY ^ 2))))) + ((q11EdgeS004G014082E2LogUp - q11EdgeS004G014082E2LogDown) / q11EdgeS004G014082E2LogDown)) + ((q11EdgeS004G014082E2LogK : Rat) * L2.lo))) = q11EdgeS004G014082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082E2LogValue : QI := ⟨((-716440702599 : Rat) / 1099511627776), ((-716440702597 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082E2LogValue_exact : logI q11EdgeS004G014082E2LogArgument = q11EdgeS004G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082E2LogArgument q11EdgeS004G014082E2LogK q11EdgeS004G014082E2LogPositive q11EdgeS004G014082E2LogValue q11EdgeS004G014082E2LogK_exact q11EdgeS004G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2LogArgument = N3.frac (16366412293826977198711699026350761804975681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (16366412293826977198711699026350761804975681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16366412293826977198711699026350761804975680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082E2LogPositive.lo = N3.frac (-716440702599) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082E2LogPositive.hi = N3.frac (-716440702597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082E2LogValue.lo = N3.frac (-716440702599) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082E2LogValue.hi = N3.frac (-716440702597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-716440702599 : Int) * 1099511627776 = (-716440702599 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082E2LogPositive.lo = q11EdgeS004G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-716440702597 : Int) * 1099511627776 = (-716440702597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082E2LogPositive.hi = q11EdgeS004G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082E2AtanMagnitude : Rat := ((734068611112389707041 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082E2AtanReduced : Rat := ((734068611112389707041 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082E2AtanRatio : Rat := ((-61300682717673010108 : Rat) / 979271341983081747473)
def q11EdgeS004G014082E2AtanDown : Rat := ((-68827515469 : Rat) / 1099511627776)
def q11EdgeS004G014082E2AtanUp : Rat := ((-17206878867 : Rat) / 274877906944)
def q11EdgeS004G014082E2AtanIndex : Nat := 1
theorem q11EdgeS004G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082E2AtanArgument = q11EdgeS004G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082E2AtanArgument = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (734068611112389707041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734068611112389707041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082E2AtanMagnitude = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (734068611112389707041 : Int) * 3978386050650000000000 = (734068611112389707041 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082E2AtanArgument = q11EdgeS004G014082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082E2AtanMagnitude = q11EdgeS004G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G014082E2AtanMagnitude = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (734068611112389707041 : Int) * 1 ≤ (1 : Int) * 3978386050650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3244317439537610292959 rfl
  have hBridge6 : q11EdgeS004G014082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082E2AtanReduced = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (734068611112389707041 : Int) * 3978386050650000000000 = (734068611112389707041 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082E2AtanMagnitude = q11EdgeS004G014082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082E2AtanIndex_exact : atIdx q11EdgeS004G014082E2AtanReduced = q11EdgeS004G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G014082E2AtanReduced = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt12 : (1 : Int) * 3978386050650000000000 ≤ (734068611112389707041 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1894162838249117656328 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (734068611112389707041 : Int) * 8 < (3 : Int) * 3978386050650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6062609263050882343671 rfl
  have hBridge25 : q11EdgeS004G014082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082E2AtanIndex]
theorem q11EdgeS004G014082E2AtanRatio_exact : (q11EdgeS004G014082E2AtanReduced - (q11EdgeS004G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082E2AtanReduced * ((q11EdgeS004G014082E2AtanIndex : Rat) / 4)) = q11EdgeS004G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G014082E2AtanReduced = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((734068611112389707041 : Int) * 4 - (1 : Int) * 3978386050650000000000) * (3978386050650000000000 : Int) = (-260527901550110292959 : Int) * 3978386050650000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082E2AtanReduced - ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-260527901550110292959) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15913544202600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (734068611112389707041 : Int) * (1 : Int) * (15913544202600000000000 : Int) = (734068611112389707041 : Int) * 3978386050650000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082E2AtanReduced * ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (734068611112389707041) (15913544202600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15913544202600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15913544202600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15913544202600000000000 + (734068611112389707041 : Int) * 1) * (15913544202600000000000 : Int) = (16647612813712389707041 : Int) * 1 * 15913544202600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082E2AtanReduced * ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16647612813712389707041) (15913544202600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15913544202600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (979271341983081747473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16647612813712389707041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-260527901550110292959 : Int) * 15913544202600000000000 * (979271341983081747473 : Int) = (-61300682717673010108 : Int) * 3978386050650000000000 * (16647612813712389707041 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082E2AtanReduced - ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082E2AtanReduced * ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61300682717673010108) (979271341983081747473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082E2AtanRatio = N3.frac (-61300682717673010108) (979271341983081747473) := rfl
  have hInt35 : (979271341983081747473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (979271341983081747473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61300682717673010108 : Int) * 979271341983081747473 = (-61300682717673010108 : Int) * 979271341983081747473 := rfl
  have hBridge38 : ((q11EdgeS004G014082E2AtanReduced - ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082E2AtanReduced * ((q11EdgeS004G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082E2AtanDown_exact : rdn q11EdgeS004G014082E2AtanRatio = q11EdgeS004G014082E2AtanDown := by
  have hBridge1 : q11EdgeS004G014082E2AtanRatio = N3.frac (-61300682717673010108) (979271341983081747473) := rfl
  have hInt2 : 0 < (979271341983081747473 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-68827515469 : Int) * 979271341983081747473 ≤ (-61300682717673010108 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185323740677600029 rfl
  have hInt4 : (-61300682717673010108 : Int) * 1099511627776 < ((-68827515469 : Int)+1) * 979271341983081747473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979086018242404147443 rfl
  have hBridge5 : (rdn q11EdgeS004G014082E2AtanRatio) = N3.frac (-68827515469) 1099511627776 := root129_rdn_cert (-68827515469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68827515469 : Int) * 1099511627776 = (-68827515469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082E2AtanRatio) = q11EdgeS004G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082E2AtanUp_exact : rup q11EdgeS004G014082E2AtanRatio = q11EdgeS004G014082E2AtanUp := by
  have hBridge1 : q11EdgeS004G014082E2AtanRatio = N3.frac (-61300682717673010108) (979271341983081747473) := rfl
  have hInt2 : 0 < (979271341983081747473 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-68827515468 : Int)-1) * 979271341983081747473 < (-61300682717673010108 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185323740677600028 rfl
  have hInt4 : (-61300682717673010108 : Int) * 1099511627776 ≤ (-68827515468 : Int) * 979271341983081747473 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979086018242404147444 rfl
  have hBridge5 : (rup q11EdgeS004G014082E2AtanRatio) = N3.frac (-68827515468) 1099511627776 := root129_rup_cert (-68827515468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082E2AtanUp = N3.frac (-17206878867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68827515468 : Int) * 274877906944 = (-17206878867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082E2AtanRatio) = q11EdgeS004G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082E2AtanH0 : Rat := ((8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G014082E2AtanH1 : Rat := ((2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G014082E2AtanH2 : Rat := ((1221008312310692156077357421934420916844800906162538275993671771481066364893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G014082E2AtanH3 : Rat := ((144249100294881915952429171037846927058784685356975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G014082E2AtanH4 : Rat := ((13255548973790202013158287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082E2AtanP1 : Rat := ((4737226885635434289961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G014082E2AtanP2 : Rat := ((22441318565987196029512046339828240225381521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G014082E2AtanP3 : Rat := ((106309617659904174925536399986430491445160687405703530406965210681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G014082E2AtanP4 : Rat := ((503612778980121620394740502834939921630215260889715632754484485283543270702910008273441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G014082E2AtanP5 : Rat := ((2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G014082E2AtanP6 : Rat := ((11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G014082E2AtanH6_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 6 0 = q11EdgeS004G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082E2AtanH5_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 5 1 = q11EdgeS004G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4737226885635434289961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH6)) = q11EdgeS004G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 5 0 q11EdgeS004G014082E2AtanH6 q11EdgeS004G014082E2AtanH5 q11EdgeS004G014082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73742b4abfabf95e : q11EdgeS004G014082E2AtanH4 = N3.frac (13255548973790202013158287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanH4_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 4 2 = q11EdgeS004G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH4 = N3.frac (13255548973790202013158287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73742b4abfabf95e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4737226885635434289961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4737226885635434289961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH5) = N3.frac (-4737226885635434289961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4737226885635434289961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255548973790202013158287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH5)) = N3.frac (13255548973790202013158287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255548973790202013158287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255548973790202013158287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH5)) = q11EdgeS004G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 4 1 q11EdgeS004G014082E2AtanH5 q11EdgeS004G014082E2AtanH4 q11EdgeS004G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2278a77d040722a2 : q11EdgeS004G014082E2AtanH3 = N3.frac (144249100294881915952429171037846927058784685356975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanH3_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 3 3 = q11EdgeS004G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH3 = N3.frac (144249100294881915952429171037846927058784685356975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2278a77d040722a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH4 = N3.frac (13255548973790202013158287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73742b4abfabf95e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4737226885635434289961 : Int) * (13255548973790202013158287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62794542982496135676518200152155983878948056807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH4) = N3.frac (-62794542982496135676518200152155983878948056807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62794542982496135676518200152155983878948056807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144249100294881915952429171037846927058784685356975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH4)) = N3.frac (144249100294881915952429171037846927058784685356975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144249100294881915952429171037846927058784685356975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144249100294881915952429171037846927058784685356975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH4)) = q11EdgeS004G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 3 2 q11EdgeS004G014082E2AtanH4 q11EdgeS004G014082E2AtanH3 q11EdgeS004G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_651c23f9598d5596 : q11EdgeS004G014082E2AtanH2 = N3.frac (1221008312310692156077357421934420916844800906162538275993671771481066364893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanH2_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 2 4 = q11EdgeS004G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH2 = N3.frac (1221008312310692156077357421934420916844800906162538275993671771481066364893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_651c23f9598d5596
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH3 = N3.frac (144249100294881915952429171037846927058784685356975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2278a77d040722a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4737226885635434289961 : Int) * (144249100294881915952429171037846927058784685356975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-683340716145636864773549216084322924729086874453132396920265202943827975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH3) = N3.frac (-683340716145636864773549216084322924729086874453132396920265202943827975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-683340716145636864773549216084322924729086874453132396920265202943827975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221008312310692156077357421934420916844800906162538275993671771481066364893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH3)) = N3.frac (1221008312310692156077357421934420916844800906162538275993671771481066364893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221008312310692156077357421934420916844800906162538275993671771481066364893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221008312310692156077357421934420916844800906162538275993671771481066364893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH3)) = q11EdgeS004G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 2 3 q11EdgeS004G014082E2AtanH3 q11EdgeS004G014082E2AtanH2 q11EdgeS004G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f22bbd43b11639c8 : q11EdgeS004G014082E2AtanH1 = N3.frac (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanH1_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 1 5 = q11EdgeS004G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH1 = N3.frac (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f22bbd43b11639c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH2 = N3.frac (1221008312310692156077357421934420916844800906162538275993671771481066364893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_651c23f9598d5596
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4737226885635434289961 : Int) * (1221008312310692156077357421934420916844800906162538275993671771481066364893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5784193404662557904697897324367495278579652467546521189120573904389207726080700203235902792739173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH2) = N3.frac (-5784193404662557904697897324367495278579652467546521189120573904389207726080700203235902792739173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5784193404662557904697897324367495278579652467546521189120573904389207726080700203235902792739173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH2)) = N3.frac (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH2)) = q11EdgeS004G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 1 4 q11EdgeS004G014082E2AtanH2 q11EdgeS004G014082E2AtanH1 q11EdgeS004G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_874f8b1372abf6c1 : q11EdgeS004G014082E2AtanH0 = N3.frac (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanH0_exact : hsum (-q11EdgeS004G014082E2AtanDown ^ 2) 0 6 = q11EdgeS004G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge8 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (-4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082E2AtanH0 = N3.frac (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_874f8b1372abf6c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082E2AtanH1 = N3.frac (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f22bbd43b11639c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4737226885635434289961 : Int) * (2461280833083988587261552173301465197087544070854387428099712483130274575550559135073285307619006107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11659645735584650437173936328018252036171510429786025536420615585850991417956206627029453799180086408206043304110067791827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH1) = N3.frac (-11659645735584650437173936328018252036171510429786025536420615585850991417956206627029453799180086408206043304110067791827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11659645735584650437173936328018252036171510429786025536420615585850991417956206627029453799180086408206043304110067791827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH1)) = N3.frac (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082E2AtanDown ^ 2)) * q11EdgeS004G014082E2AtanH1)) = q11EdgeS004G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082E2AtanDown ^ 2) 0 5 q11EdgeS004G014082E2AtanH1 q11EdgeS004G014082E2AtanH0 q11EdgeS004G014082E2AtanH1_exact hBridge33
theorem q11EdgeS004G014082E2AtanP0_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35b8595c4b3d883e : q11EdgeS004G014082E2AtanP1 = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP1_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP1 = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35b8595c4b3d883e
  have hBridge2 : q11EdgeS004G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP0 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4737226885635434289961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4737226885635434289961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP0 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 0 q11EdgeS004G014082E2AtanP0 q11EdgeS004G014082E2AtanP1 q11EdgeS004G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20c689c32a460e5e : q11EdgeS004G014082E2AtanP2 = N3.frac (22441318565987196029512046339828240225381521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP2_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP2 = N3.frac (22441318565987196029512046339828240225381521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c689c32a460e5e
  have hBridge2 : q11EdgeS004G014082E2AtanP1 = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35b8595c4b3d883e
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4737226885635434289961 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22441318565987196029512046339828240225381521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP1 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (22441318565987196029512046339828240225381521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22441318565987196029512046339828240225381521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22441318565987196029512046339828240225381521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP1 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 1 q11EdgeS004G014082E2AtanP1 q11EdgeS004G014082E2AtanP2 q11EdgeS004G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c6901de6580d395 : q11EdgeS004G014082E2AtanP3 = N3.frac (106309617659904174925536399986430491445160687405703530406965210681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP3_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP3 = N3.frac (106309617659904174925536399986430491445160687405703530406965210681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c6901de6580d395
  have hBridge2 : q11EdgeS004G014082E2AtanP2 = N3.frac (22441318565987196029512046339828240225381521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c689c32a460e5e
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22441318565987196029512046339828240225381521 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106309617659904174925536399986430491445160687405703530406965210681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP2 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (106309617659904174925536399986430491445160687405703530406965210681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106309617659904174925536399986430491445160687405703530406965210681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106309617659904174925536399986430491445160687405703530406965210681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP2 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 2 q11EdgeS004G014082E2AtanP2 q11EdgeS004G014082E2AtanP3 q11EdgeS004G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6faad671f9b8d5fa : q11EdgeS004G014082E2AtanP4 = N3.frac (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP4_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP4 = N3.frac (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6faad671f9b8d5fa
  have hBridge2 : q11EdgeS004G014082E2AtanP3 = N3.frac (106309617659904174925536399986430491445160687405703530406965210681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c6901de6580d395
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106309617659904174925536399986430491445160687405703530406965210681 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP3 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP3 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 3 q11EdgeS004G014082E2AtanP3 q11EdgeS004G014082E2AtanP4 q11EdgeS004G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ee8a6ff34f320d9 : q11EdgeS004G014082E2AtanP5 = N3.frac (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP5_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP5 = N3.frac (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ee8a6ff34f320d9
  have hBridge2 : q11EdgeS004G014082E2AtanP4 = N3.frac (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6faad671f9b8d5fa
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503612778980121620394740502834939921630215260889715632754484485283543270702910008273441 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP4 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP4 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 4 q11EdgeS004G014082E2AtanP4 q11EdgeS004G014082E2AtanP5 q11EdgeS004G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_204a4dc061d6a74e : q11EdgeS004G014082E2AtanP6 = N3.frac (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanP6_exact : (q11EdgeS004G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G014082E2AtanP6 = N3.frac (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_204a4dc061d6a74e
  have hBridge2 : q11EdgeS004G014082E2AtanP5 = N3.frac (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ee8a6ff34f320d9
  have hBridge3 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68827515469 : Int) * (-68827515469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4737226885635434289961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082E2AtanDown ^ 2) = (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanDown) := pow_two q11EdgeS004G014082E2AtanDown
  have hBridge10 : (q11EdgeS004G014082E2AtanDown ^ 2) = N3.frac (4737226885635434289961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2385727996534207849330248630217052822064216918907238735396373334227135713579397010905840371144999617369225801 : Int) * (4737226885635434289961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082E2AtanP5 * (q11EdgeS004G014082E2AtanDown ^ 2)) = N3.frac (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082E2AtanP5 * (q11EdgeS004G014082E2AtanDown ^ 2)) = q11EdgeS004G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082E2AtanDown ^ 2) 5 q11EdgeS004G014082E2AtanP5 q11EdgeS004G014082E2AtanP6 q11EdgeS004G014082E2AtanP5_exact hBridge19
def q11EdgeS004G014082E2AtanSeries : QI := ⟨((-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621 : Rat) / (45045 * 2 ^ 520)), ((-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G014082E2AtanShifted : QI := ⟨((2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G014082E2AtanPositive : QI := ⟨((2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G014082E2AtanValue : QI := ⟨((25077382949 : Rat) / 137438953472), ((100309531797 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c9cec53764b8579d : q11EdgeS004G014082E2AtanSeries.lo = N3.frac (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e428d43d9ca0af8c : q11EdgeS004G014082E2AtanSeries.hi = N3.frac (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanSeries_exact : atser q11EdgeS004G014082E2AtanRatio = q11EdgeS004G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082E2AtanRatio q11EdgeS004G014082E2AtanDown q11EdgeS004G014082E2AtanUp q11EdgeS004G014082E2AtanH0 q11EdgeS004G014082E2AtanP6 q11EdgeS004G014082E2AtanSeries
    q11EdgeS004G014082E2AtanDown_exact q11EdgeS004G014082E2AtanUp_exact q11EdgeS004G014082E2AtanH0_exact q11EdgeS004G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2AtanDown = N3.frac (-68827515469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082E2AtanUp = N3.frac (-17206878867) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G014082E2AtanH0 = N3.frac (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_874f8b1372abf6c1
  have hBridge7 : q11EdgeS004G014082E2AtanP6 = N3.frac (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_204a4dc061d6a74e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-68827515469 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68827515468 rfl
  have hBridge11 : q11EdgeS004G014082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-68827515469 : Int) * (8935836181835553612720585994662417892516259061723473446421814054827493018870398532764691695316497499517198447581459996756013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-615031403033736463093704967722372318930105199904783794434008149557680889882791863920056720996412066498919796182455723564329174576265097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) = N3.frac (-615031403033736463093704967722372318930105199904783794434008149557680889882791863920056720996412066498919796182455723564329174576265097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082E2AtanDown) = N3.frac (68827515469) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-68827515469) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (68827515469 : Int) * (11301734806995009621543076488385405421889295394021643110644405252247588046441073223008894415129948870382740980571490564630716483761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) = N3.frac (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat)) = N3.frac (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-615031403033736463093704967722372318930105199904783794434008149557680889882791863920056720996412066498919796182455723564329174576265097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) - (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat))) = N3.frac (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-615031403033736463093704967722372318930105199904783794434008149557680889882791863920056720996412066498919796182455723564329174576265097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (777870327254984754132559932654196690508921949937535091318675081057375713284362457653606367081944263521447180790904495297508183058613514798909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9665855459016834669908773618181938937534680843252369032502021188281699483611250847884110398102308419264077410089519203715253673311743961917837825780381190588251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) + (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat))) = N3.frac (-9665855459016834669908773618181938937534680843252369032502021188281699483611250847884110398102308419264077410089519203715253673311743961917837825780381190588251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17206878867 : Int) * 1099511627776 - (-68827515469 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G014082E2AtanUp - q11EdgeS004G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9665855459016834669908773618181938937534680843252369032502021188281699483611250847884110398102308419264077410089519203715253673311743961917837825780381190588251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) + (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G014082E2AtanUp - q11EdgeS004G014082E2AtanDown)) = N3.frac (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082E2AtanSeries.lo = N3.frac (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cec53764b8579d
  have hBridge53 : q11EdgeS004G014082E2AtanSeries.hi = N3.frac (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e428d43d9ca0af8c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) - (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat))) = q11EdgeS004G014082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082E2AtanDown * q11EdgeS004G014082E2AtanH0) + (((-q11EdgeS004G014082E2AtanDown) * q11EdgeS004G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G014082E2AtanUp - q11EdgeS004G014082E2AtanDown)) = q11EdgeS004G014082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3274fe708b97ea9f : q11EdgeS004G014082E2AtanShifted.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e80f178b7728943e : q11EdgeS004G014082E2AtanShifted.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanShifted_exact : atanS q11EdgeS004G014082E2AtanReduced = q11EdgeS004G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082E2AtanReduced q11EdgeS004G014082E2AtanRatio q11EdgeS004G014082E2AtanIndex q11EdgeS004G014082E2AtanSeries q11EdgeS004G014082E2AtanShifted
    q11EdgeS004G014082E2AtanIndex_exact q11EdgeS004G014082E2AtanRatio_exact q11EdgeS004G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082E2AtanSeries.lo = N3.frac (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cec53764b8579d
  have hBridge9 : q11EdgeS004G014082E2AtanSeries.hi = N3.frac (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e428d43d9ca0af8c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9665855459016840060550141495226285076175014136835434259331134255399882322029562575497803458734139958756201287963265407344216554279896373649546421972038747027621 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082E2AtanSeries.lo) = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9665855458876215506459789748119354890318647667009923429165677562791248758364925977908974055743989230851582414248624799602889911983418507853364284968759349610331 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082E2AtanSeries.hi) = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082E2AtanShifted.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3274fe708b97ea9f
  have hBridge21 : q11EdgeS004G014082E2AtanShifted.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80f178b7728943e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082E2AtanSeries.lo) = q11EdgeS004G014082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082E2AtanSeries.hi) = q11EdgeS004G014082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d4e4fb4605b9bd35 : q11EdgeS004G014082E2AtanPositive.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7dafc0b4ef8aa3e : q11EdgeS004G014082E2AtanPositive.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082E2AtanPositive_exact : atanP q11EdgeS004G014082E2AtanMagnitude = q11EdgeS004G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082E2AtanMagnitude q11EdgeS004G014082E2AtanReduced q11EdgeS004G014082E2AtanShifted q11EdgeS004G014082E2AtanPositive
    q11EdgeS004G014082E2AtanReduced_exact q11EdgeS004G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2AtanMagnitude = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hInt5 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (734068611112389707041 : Int) * 1 ≤ (1 : Int) * 3978386050650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3244317439537610292959 rfl
  have hBridge8 : q11EdgeS004G014082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082E2AtanShifted.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3274fe708b97ea9f
  have hBridge10 : q11EdgeS004G014082E2AtanShifted.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80f178b7728943e
  have hBridge11 : q11EdgeS004G014082E2AtanPositive.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e4fb4605b9bd35
  have hBridge12 : q11EdgeS004G014082E2AtanPositive.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7dafc0b4ef8aa3e
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G014082E2AtanShifted.lo = q11EdgeS004G014082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G014082E2AtanShifted.hi = q11EdgeS004G014082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G014082E2AtanValue_exact : atanI q11EdgeS004G014082E2AtanArgument = q11EdgeS004G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082E2AtanArgument q11EdgeS004G014082E2AtanMagnitude q11EdgeS004G014082E2AtanPositive q11EdgeS004G014082E2AtanValue
    q11EdgeS004G014082E2AtanMagnitude_exact q11EdgeS004G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2AtanArgument = N3.frac (734068611112389707041) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (734068611112389707041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734068611112389707041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082E2AtanPositive.lo = N3.frac (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e4fb4605b9bd35
  have hBridge10 : q11EdgeS004G014082E2AtanPositive.hi = N3.frac (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7dafc0b4ef8aa3e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (200619063592 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5448254441560985031528728204477119602394464631347727074458103637266599149989276961797721653023280540393056473596529556297658044505439686415120339400785050116075137647062810624 rfl
  have hInt13 : (2690399636676549499432510744635508139734560948887830237923828230596418783725954888631862461142136052982475936985493985137467086372627027386721121895166324656682848139204065899 : Int) * 1099511627776 < ((200619063592 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9296733551707186021945684784882800778765399465053258269769382330322435535915579570673968477858754735493112595056064783563361087605501066593598013125559141883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G014082E2AtanPositive.lo) = N3.frac (200619063592) 1099511627776 := root129_rdn_cert (200619063592 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((200619063594 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5448819723701852835525682841761845100204493413349814492135245993082328522342894247721607867435999309815148580891777730821708168236233597556630246216290932727606546583789764607 rfl
  have hInt17 : (2690399636689960502011205713594125683953361130402582834553672744079808519503887075150325805304723995561028142331433223511250098251890630696968952949160182387341131096698160533 : Int) * 1099511627776 ≤ (200619063594 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9296168269566318217948730147598075280955370683051170852092239974506706163561962284750082263446035966071020487760816609039310963874707155452088106310053259272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G014082E2AtanPositive.hi) = N3.frac (200619063594) 1099511627776 := root129_rup_cert (200619063594 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082E2AtanValue.lo = N3.frac (25077382949) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G014082E2AtanValue.hi = N3.frac (100309531797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (200619063592 : Int) * 137438953472 = (25077382949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082E2AtanPositive.lo) = q11EdgeS004G014082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (200619063594 : Int) * 549755813888 = (100309531797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082E2AtanPositive.hi) = q11EdgeS004G014082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082E2 : EV := ⟨⟨((-48528376441 : Rat) / 1099511627776), ((-24264188219 : Rat) / 549755813888)⟩, ⟨((-716440702599 : Rat) / 2199023255552), ((-716440702597 : Rat) / 2199023255552)⟩, ⟨((25077382949 : Rat) / 137438953472), ((100309531797 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082E2AtU_exact : edge q11EdgeS004G014082E2U q11EdgeS004G014082Y = q11EdgeS004G014082E2 := by
  refine q11Edge082_exact q11EdgeS004G014082E2U q11EdgeS004G014082Y q11EdgeS004G014082E2LogArgument q11EdgeS004G014082E2AtanArgument q11EdgeS004G014082E2LogValue q11EdgeS004G014082E2AtanValue q11EdgeS004G014082E2
    q11EdgeS004G014082E2LogArgument_exact q11EdgeS004G014082E2AtanArgument_exact q11EdgeS004G014082E2LogValue_exact q11EdgeS004G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082E2U = N3.frac (734068611112389707041) (5603632866192731045000) := rfl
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
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (734068611112389707041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734068611112389707041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082E2LogValue.lo = N3.frac (-716440702599) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082E2LogValue.hi = N3.frac (-716440702597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-716440702599 : Int) * (2199023255552 : Int) = (-716440702599 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) = N3.frac (-716440702599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-716440702597 : Int) * (2199023255552 : Int) = (-716440702597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) = N3.frac (-716440702597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082E2AtanValue.lo = N3.frac (25077382949) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G014082E2AtanValue.hi = N3.frac (100309531797) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-716440702599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2915463958151 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2915463958151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (734068611112389707041 : Int) * (-2915463958151 : Int) * (12322518988333324222053839011840000 : Int) = (-2140150578508134838406185174041191 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2140150578508134838406185174041191) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1203370994954426193559945216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (25077382949 : Int) * (1203370994954426193559945216 : Int) = (155886735173609000573203125 : Int) * 1120726573238546209 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.lo) = N3.frac (155886735173609000573203125) (1203370994954426193559945216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1203370994954426193559945216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2140150578508134838406185174041191 : Int) * 1203370994954426193559945216 + (155886735173609000573203125 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (-543870410330378672536585174041191 : Int) * 12322518988333324222053839011840000 * 1203370994954426193559945216 := rfl
  have hBridge57 : ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.lo)) = N3.frac (-543870410330378672536585174041191) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-716440702597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2915463958149 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2915463958149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (734068611112389707041 : Int) * (-2915463958149 : Int) * (12322518988333324222053839011840000 : Int) = (-2140150578506666701183960394627109 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2140150578506666701183960394627109) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (100309531797 : Int) * (4813483979817704774239780864 : Int) = (623546940700652230496953125 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.hi) = N3.frac (623546940700652230496953125) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2140150578506666701183960394627109 : Int) * 4813483979817704774239780864 + (623546940700652230496953125 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (-543870410312996991111760394627109 : Int) * 12322518988333324222053839011840000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.hi)) = N3.frac (-543870410312996991111760394627109) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-48528376441 : Int) * 12322518988333324222053839011840000 ≤ (-543870410330378672536585174041191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5654344849557342113284799577718784 rfl
  have hInt80 : (-543870410330378672536585174041191 : Int) * 1099511627776 < ((-48528376441 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6668174138775982108769039434121215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.lo))) = N3.frac (-48528376441) 1099511627776 := root129_rdn_cert (-48528376441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-48528376438 : Int)-1) * 12322518988333324222053839011840000 < (-543870410312996991111760394627109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120667709783649858334556910780415 rfl
  have hInt84 : (-543870410312996991111760394627109 : Int) * 1099511627776 ≤ (-48528376438 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12201851278549674363719282101059584 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.hi))) = N3.frac (-48528376438) 1099511627776 := root129_rup_cert (-48528376438 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082E2.g.lo = N3.frac (-48528376441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-48528376441 : Int) * 1099511627776 = (-48528376441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.lo))) = q11EdgeS004G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082E2.g.hi = N3.frac (-24264188219) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-48528376438 : Int) * 549755813888 = (-24264188219 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082E2AtanValue.hi))) = q11EdgeS004G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082E2.l.lo = N3.frac (-716440702599) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-716440702599 : Int) * 2199023255552 = (-716440702599 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.lo) = q11EdgeS004G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082E2.l.hi = N3.frac (-716440702597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-716440702597 : Int) * 2199023255552 = (-716440702597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082E2LogValue.hi) = q11EdgeS004G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082E2.a.lo = N3.frac (25077382949) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25077382949 : Int) * 137438953472 = (25077382949 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G014082E2AtanValue.lo = q11EdgeS004G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082E2.a.hi = N3.frac (100309531797) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100309531797 : Int) * 549755813888 = (100309531797 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082E2AtanValue.hi = q11EdgeS004G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082E2_exact : edge (q11EdgeS004G014082X - 2) q11EdgeS004G014082Y = q11EdgeS004G014082E2 := by
  rw [q11EdgeS004G014082E2U_exact]
  exact q11EdgeS004G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
