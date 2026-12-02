/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P00U : Rat := ((673735681798692112311 : Rat) / 312848121442548445000)
def q11EdgeS001G003082P00LogArgument : Rat := ((454490263821519853914925477849807037760721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082P00AtanArgument : Rat := ((673735681798692112311 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082P00U_exact : q11EdgeS001G003082X - pinnedEdge 0 = q11EdgeS001G003082P00U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (8 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (673735681798692112311 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 0) = N3.frac (673735681798692112311) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P00U = N3.frac (673735681798692112311) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673735681798692112311 : Int) * 312848121442548445000 = (673735681798692112311 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 0) = q11EdgeS001G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P00LogArgument_exact : q11EdgeS001G003082P00U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P00LogArgument := by
  have hBridge1 : q11EdgeS001G003082P00U = N3.frac (673735681798692112311) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673735681798692112311 : Int) * (673735681798692112311 : Int) * (97873947090131540135292816171918025000000 : Int) = (453919768928748510032269227849807037760721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082P00U * q11EdgeS001G003082P00U) = N3.frac (453919768928748510032269227849807037760721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00U ^ 2) = (q11EdgeS001G003082P00U * q11EdgeS001G003082P00U) := pow_two q11EdgeS001G003082P00U
  have hBridge8 : (q11EdgeS001G003082P00U ^ 2) = N3.frac (453919768928748510032269227849807037760721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((453919768928748510032269227849807037760721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P00U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P00LogArgument = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 = (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P00U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P00AtanArgument_exact : q11EdgeS001G003082P00U / q11EdgeS001G003082Y = q11EdgeS001G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P00U = N3.frac (673735681798692112311) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673735681798692112311 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (673735681798692112311 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P00U / q11EdgeS001G003082Y) = N3.frac (673735681798692112311) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P00AtanArgument = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673735681798692112311 : Int) * 23885034912500000000 = (673735681798692112311 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P00U / q11EdgeS001G003082Y) = q11EdgeS001G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P00LogK : Int := 2
def q11EdgeS001G003082P00LogDown : Rat := ((1276430921199 : Rat) / 1099511627776)
def q11EdgeS001G003082P00LogUp : Rat := ((79776932575 : Rat) / 68719476736)
def q11EdgeS001G003082P00LogY : Rat := ((176919293423 : Rat) / 2375942548975)
theorem q11EdgeS001G003082P00LogK_exact : logRed q11EdgeS001G003082P00LogArgument = q11EdgeS001G003082P00LogK := by
  have hBridge1 : q11EdgeS001G003082P00LogArgument = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28580754910914921782848952119427956269681 : Int) * 454490263821519853914925477849807037760721 + (-132718412058295831144726837867045078831865 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P00LogArgument.num = (454490263821519853914925477849807037760721 : Int) ∧ q11EdgeS001G003082P00LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (28580754910914921782848952119427956269681) (-132718412058295831144726837867045078831865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454490263821519853914925477849807037760721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454490263821519853914925477849807037760721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454490263821519853914925477849807037760721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454490263821519853914925477849807037760721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P00LogArgument / pow2z (2 : Int)) = N3.frac (454490263821519853914925477849807037760721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391495788360526160541171264687672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391495788360526160541171264687672099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454490263821519853914925477849807037760721 : Int) * 3 ≤ (4 : Int) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202512361977545080419908625201267286717837 rfl
  have hBridge42 : (q11EdgeS001G003082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391495788360526160541171264687672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391495788360526160541171264687672099999999 rfl
  have hInt45 : (2 : Int) * 391495788360526160541171264687672100000000 ≤ (454490263821519853914925477849807037760721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580479214743507240662433904174076913282163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454490263821519853914925477849807037760721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G003082P00LogDown_exact : rdn (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK) = q11EdgeS001G003082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogArgument = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454490263821519853914925477849807037760721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK) = N3.frac (454490263821519853914925477849807037760721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276430921199 : Int) * 391495788360526160541171264687672100000000 ≤ (454490263821519853914925477849807037760721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187827888395636620662810913940196805386496 rfl
  have hInt18 : (454490263821519853914925477849807037760721 : Int) * 1099511627776 < ((1276430921199 : Int)+1) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203667899964889539878360350747475294613503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK)) = N3.frac (1276430921199) 1099511627776 := root129_rdn_cert (1276430921199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P00LogDown = N3.frac (1276430921199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276430921199 : Int) * 1099511627776 = (1276430921199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK)) = q11EdgeS001G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P00LogUp_exact : rup (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK) = q11EdgeS001G003082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogArgument = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454490263821519853914925477849807037760721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (454490263821519853914925477849807037760721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK) = N3.frac (454490263821519853914925477849807037760721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276430921200 : Int)-1) * 391495788360526160541171264687672100000000 < (454490263821519853914925477849807037760721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187827888395636620662810913940196805386495 rfl
  have hInt18 : (454490263821519853914925477849807037760721 : Int) * 1099511627776 ≤ (1276430921200 : Int) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203667899964889539878360350747475294613504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK)) = N3.frac (1276430921200) 1099511627776 := root129_rup_cert (1276430921200 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P00LogUp = N3.frac (79776932575) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276430921200 : Int) * 68719476736 = (79776932575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P00LogArgument / pow2z q11EdgeS001G003082P00LogK)) = q11EdgeS001G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P00LogY_exact : logCoordinate q11EdgeS001G003082P00LogDown = q11EdgeS001G003082P00LogY := by
  have hBridge1 : q11EdgeS001G003082P00LogDown = N3.frac (1276430921199) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276430921199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176919293423 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P00LogDown - (1 : Rat)) = N3.frac (176919293423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276430921199 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375942548975 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P00LogDown + (1 : Rat)) = N3.frac (2375942548975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176919293423 : Int) * 1099511627776 * (2375942548975 : Int) = (176919293423 : Int) * 1099511627776 * (2375942548975 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P00LogDown - (1 : Rat)) / (q11EdgeS001G003082P00LogDown + (1 : Rat))) = N3.frac (176919293423) (2375942548975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P00LogDown = ((q11EdgeS001G003082P00LogDown - (1 : Rat)) / (q11EdgeS001G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P00LogDown = N3.frac (176919293423) (2375942548975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt23 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176919293423 : Int) * 2375942548975 = (176919293423 : Int) * 2375942548975 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P00LogDown = q11EdgeS001G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P00LogH0 : Rat := ((3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012 : Rat) / 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125)
def q11EdgeS001G003082P00LogH1 : Rat := ((235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903 : Rat) / 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125)
def q11EdgeS001G003082P00LogH2 : Rat := ((25032423093426136744050194340686498629034243967101465092414316355022406155232 : Rat) / 124666235366096043916964961402101460779388091832008449232080653838626220703125)
def q11EdgeS001G003082P00LogH3 : Rat := ((3168518770349334707938169554355402677692471929425583 : Rat) / 22083961170198903161657787674168326434726495458203125)
def q11EdgeS001G003082P00LogH4 : Rat := ((62377836883795665148569236 : Rat) / 558865196606952207081511875)
def q11EdgeS001G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P00LogP1 : Rat := ((31300436385293571056929 : Rat) / 5645102996029820273550625)
def q11EdgeS001G003082P00LogP2 : Rat := ((979717317909809672608852939888796410158911041 : Rat) / 31867187835784853047125234739059634104944437890625)
def q11EdgeS001G003082P00LogP3 : Rat := ((30665579584806435473461506359494509428760845645550679292154057653089 : Rat) / 179893557526834118206298645601878009782666799180387372629265012754150390625)
def q11EdgeS001G003082P00LogP4 : Rat := ((959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681 : Rat) / 1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625)
def q11EdgeS001G003082P00LogP5 : Rat := ((30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649 : Rat) / 5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625)
def q11EdgeS001G003082P00LogP6 : Rat := ((940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921 : Rat) / 32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625)
theorem q11EdgeS001G003082P00LogH6_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 6 0 = q11EdgeS001G003082P00LogH6 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P00LogH5_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 5 1 = q11EdgeS001G003082P00LogH5 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5645102996029820273550625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH6)) = q11EdgeS001G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 5 0 q11EdgeS001G003082P00LogH6 q11EdgeS001G003082P00LogH5 q11EdgeS001G003082P00LogH6_exact hBridge32
theorem q11EdgeS001G003082P00LogH4_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 4 2 = q11EdgeS001G003082P00LogH4 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH4 = N3.frac (62377836883795665148569236) (558865196606952207081511875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62096132956328023009056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (1 : Int) * (62096132956328023009056875 : Int) = (31300436385293571056929 : Int) * 5645102996029820273550625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH5) = N3.frac (31300436385293571056929) (62096132956328023009056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62096132956328023009056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558865196606952207081511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62096132956328023009056875 + (31300436385293571056929 : Int) * 9) * (558865196606952207081511875 : Int) = (62377836883795665148569236 : Int) * 9 * 62096132956328023009056875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH5)) = N3.frac (62377836883795665148569236) (558865196606952207081511875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558865196606952207081511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558865196606952207081511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62377836883795665148569236 : Int) * 558865196606952207081511875 = (62377836883795665148569236 : Int) * 558865196606952207081511875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH5)) = q11EdgeS001G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 4 1 q11EdgeS001G003082P00LogH5 q11EdgeS001G003082P00LogH4 q11EdgeS001G003082P00LogH5_exact hBridge32
theorem q11EdgeS001G003082P00LogH3_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 3 3 = q11EdgeS001G003082P00LogH3 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH3 = N3.frac (3168518770349334707938169554355402677692471929425583) (22083961170198903161657787674168326434726495458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH4 = N3.frac (62377836883795665148569236) (558865196606952207081511875) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558865196606952207081511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3154851595742700451665398239166903776389499351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (62377836883795665148569236 : Int) * (3154851595742700451665398239166903776389499351171875 : Int) = (1952453515233465181824473598356985900424654036244 : Int) * 5645102996029820273550625 * 558865196606952207081511875 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH4) = N3.frac (1952453515233465181824473598356985900424654036244) (3154851595742700451665398239166903776389499351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3154851595742700451665398239166903776389499351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22083961170198903161657787674168326434726495458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3154851595742700451665398239166903776389499351171875 + (1952453515233465181824473598356985900424654036244 : Int) * 7) * (22083961170198903161657787674168326434726495458203125 : Int) = (3168518770349334707938169554355402677692471929425583 : Int) * 7 * 3154851595742700451665398239166903776389499351171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH4)) = N3.frac (3168518770349334707938169554355402677692471929425583) (22083961170198903161657787674168326434726495458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22083961170198903161657787674168326434726495458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22083961170198903161657787674168326434726495458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3168518770349334707938169554355402677692471929425583 : Int) * 22083961170198903161657787674168326434726495458203125 = (3168518770349334707938169554355402677692471929425583 : Int) * 22083961170198903161657787674168326434726495458203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH4)) = q11EdgeS001G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 3 2 q11EdgeS001G003082P00LogH4 q11EdgeS001G003082P00LogH3 q11EdgeS001G003082P00LogH4_exact hBridge32
theorem q11EdgeS001G003082P00LogH2_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 2 4 = q11EdgeS001G003082P00LogH2 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH2 = N3.frac (25032423093426136744050194340686498629034243967101465092414316355022406155232) (124666235366096043916964961402101460779388091832008449232080653838626220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH3 = N3.frac (3168518770349334707938169554355402677692471929425583) (22083961170198903161657787674168326434726495458203125) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22083961170198903161657787674168326434726495458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (3168518770349334707938169554355402677692471929425583 : Int) * (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) = (99176020206927960657202060266206473156625600699775245998185587297162014607 : Int) * 5645102996029820273550625 * 22083961170198903161657787674168326434726495458203125 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH3) = N3.frac (99176020206927960657202060266206473156625600699775245998185587297162014607) (124666235366096043916964961402101460779388091832008449232080653838626220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124666235366096043916964961402101460779388091832008449232080653838626220703125 + (99176020206927960657202060266206473156625600699775245998185587297162014607 : Int) * 5) * (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) = (25032423093426136744050194340686498629034243967101465092414316355022406155232 : Int) * 5 * 124666235366096043916964961402101460779388091832008449232080653838626220703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH3)) = N3.frac (25032423093426136744050194340686498629034243967101465092414316355022406155232) (124666235366096043916964961402101460779388091832008449232080653838626220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25032423093426136744050194340686498629034243967101465092414316355022406155232 : Int) * 124666235366096043916964961402101460779388091832008449232080653838626220703125 = (25032423093426136744050194340686498629034243967101465092414316355022406155232 : Int) * 124666235366096043916964961402101460779388091832008449232080653838626220703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH3)) = q11EdgeS001G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 2 3 q11EdgeS001G003082P00LogH3 q11EdgeS001G003082P00LogH2 q11EdgeS001G003082P00LogH3_exact hBridge32
theorem q11EdgeS001G003082P00LogH1_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 1 5 = q11EdgeS001G003082P00LogH1 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH1 = N3.frac (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903) (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH2 = N3.frac (25032423093426136744050194340686498629034243967101465092414316355022406155232) (124666235366096043916964961402101460779388091832008449232080653838626220703125) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124666235366096043916964961402101460779388091832008449232080653838626220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (25032423093426136744050194340686498629034243967101465092414316355022406155232 : Int) * (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) = (783525766605538499758485153883288865871299256988795333453368874145408368624186549488788173483202528 : Int) * 5645102996029820273550625 * 124666235366096043916964961402101460779388091832008449232080653838626220703125 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH2) = N3.frac (783525766605538499758485153883288865871299256988795333453368874145408368624186549488788173483202528) (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 + (783525766605538499758485153883288865871299256988795333453368874145408368624186549488788173483202528 : Int) * 3) * (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) = (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903 : Int) * 3 * 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH2)) = N3.frac (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903) (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903 : Int) * 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 = (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903 : Int) * 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH2)) = q11EdgeS001G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 1 4 q11EdgeS001G003082P00LogH2 q11EdgeS001G003082P00LogH1 q11EdgeS001G003082P00LogH2_exact hBridge32
theorem q11EdgeS001G003082P00LogH0_exact : hsum (q11EdgeS001G003082P00LogY ^ 2) 0 6 = q11EdgeS001G003082P00LogH0 := by
  have hBridge1 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt2 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge6 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge8 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P00LogH0 = N3.frac (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012) (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P00LogH1 = N3.frac (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903) (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125) := rfl
  have hInt19 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31300436385293571056929 : Int) * (235368105356241377026608506373985900733846023408244224656907545026636980645047155192395122249410936903 : Int) * (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) = (7367124408830108247782968013179356543379185346303948492232284995817462413562879222291149769290861260637344148349265839950887 : Int) * 5645102996029820273550625 * 703753738768907515580550063660307835603924172453766287970362528457474716829268905928719002227783203125 := rfl
  have hBridge23 : ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH1) = N3.frac (7367124408830108247782968013179356543379185346303948492232284995817462413562879222291149769290861260637344148349265839950887) (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 + (7367124408830108247782968013179356543379185346303948492232284995817462413562879222291149769290861260637344148349265839950887 : Int) * 1) * (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) = (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012 : Int) * 1 * 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH1)) = N3.frac (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012) (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012 : Int) * 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 = (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012 : Int) * 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P00LogY ^ 2) * q11EdgeS001G003082P00LogH1)) = q11EdgeS001G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 0 5 q11EdgeS001G003082P00LogH1 q11EdgeS001G003082P00LogH0 q11EdgeS001G003082P00LogH1_exact hBridge32
theorem q11EdgeS001G003082P00LogP0_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P00LogP0 := by
  have hBridge1 : q11EdgeS001G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P00LogP1_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P00LogP1 := by
  have hBridge1 : q11EdgeS001G003082P00LogP1 = N3.frac (31300436385293571056929) (5645102996029820273550625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31300436385293571056929 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 1 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP0 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31300436385293571056929 : Int) * 5645102996029820273550625 = (31300436385293571056929 : Int) * 5645102996029820273550625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP0 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 0 q11EdgeS001G003082P00LogP0 q11EdgeS001G003082P00LogP1 q11EdgeS001G003082P00LogP0_exact hBridge19
theorem q11EdgeS001G003082P00LogP2_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P00LogP2 := by
  have hBridge1 : q11EdgeS001G003082P00LogP2 = N3.frac (979717317909809672608852939888796410158911041) (31867187835784853047125234739059634104944437890625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP1 = N3.frac (31300436385293571056929) (5645102996029820273550625) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31867187835784853047125234739059634104944437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31300436385293571056929 : Int) * (31300436385293571056929 : Int) * (31867187835784853047125234739059634104944437890625 : Int) = (979717317909809672608852939888796410158911041 : Int) * 5645102996029820273550625 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP1 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (979717317909809672608852939888796410158911041) (31867187835784853047125234739059634104944437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31867187835784853047125234739059634104944437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31867187835784853047125234739059634104944437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (979717317909809672608852939888796410158911041 : Int) * 31867187835784853047125234739059634104944437890625 = (979717317909809672608852939888796410158911041 : Int) * 31867187835784853047125234739059634104944437890625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP1 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 1 q11EdgeS001G003082P00LogP1 q11EdgeS001G003082P00LogP2 q11EdgeS001G003082P00LogP1_exact hBridge19
theorem q11EdgeS001G003082P00LogP3_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P00LogP3 := by
  have hBridge1 : q11EdgeS001G003082P00LogP3 = N3.frac (30665579584806435473461506359494509428760845645550679292154057653089) (179893557526834118206298645601878009782666799180387372629265012754150390625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP2 = N3.frac (979717317909809672608852939888796410158911041) (31867187835784853047125234739059634104944437890625) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (31867187835784853047125234739059634104944437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179893557526834118206298645601878009782666799180387372629265012754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (979717317909809672608852939888796410158911041 : Int) * (31300436385293571056929 : Int) * (179893557526834118206298645601878009782666799180387372629265012754150390625 : Int) = (30665579584806435473461506359494509428760845645550679292154057653089 : Int) * 31867187835784853047125234739059634104944437890625 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP2 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (30665579584806435473461506359494509428760845645550679292154057653089) (179893557526834118206298645601878009782666799180387372629265012754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179893557526834118206298645601878009782666799180387372629265012754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179893557526834118206298645601878009782666799180387372629265012754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30665579584806435473461506359494509428760845645550679292154057653089 : Int) * 179893557526834118206298645601878009782666799180387372629265012754150390625 = (30665579584806435473461506359494509428760845645550679292154057653089 : Int) * 179893557526834118206298645601878009782666799180387372629265012754150390625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP2 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 2 q11EdgeS001G003082P00LogP2 q11EdgeS001G003082P00LogP3 q11EdgeS001G003082P00LogP2_exact hBridge19
theorem q11EdgeS001G003082P00LogP4_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P00LogP4 := by
  have hBridge1 : q11EdgeS001G003082P00LogP4 = N3.frac (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681) (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP3 = N3.frac (30665579584806435473461506359494509428760845645550679292154057653089) (179893557526834118206298645601878009782666799180387372629265012754150390625) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (179893557526834118206298645601878009782666799180387372629265012754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30665579584806435473461506359494509428760845645550679292154057653089 : Int) * (31300436385293571056929 : Int) * (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 : Int) = (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681 : Int) * 179893557526834118206298645601878009782666799180387372629265012754150390625 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP3 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681) (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681 : Int) * 1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 = (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681 : Int) * 1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP3 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 3 q11EdgeS001G003082P00LogP3 q11EdgeS001G003082P00LogP4 q11EdgeS001G003082P00LogP3_exact hBridge19
theorem q11EdgeS001G003082P00LogP5_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P00LogP5 := by
  have hBridge1 : q11EdgeS001G003082P00LogP5 = N3.frac (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649) (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP4 = N3.frac (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681) (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (959846023012391072685741225803455966083864796674536972964541051416166223525578338951703681 : Int) * (31300436385293571056929 : Int) * (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 : Int) = (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649 : Int) * 1015517660561194106176839918701742908519371100221884975426208554772690789075424106679248199462890625 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP4 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649) (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649 : Int) * 5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 = (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649 : Int) * 5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP4 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 4 q11EdgeS001G003082P00LogP4 q11EdgeS001G003082P00LogP5 q11EdgeS001G003082P00LogP4_exact hBridge19
theorem q11EdgeS001G003082P00LogP6_exact : (q11EdgeS001G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P00LogP6 := by
  have hBridge1 : q11EdgeS001G003082P00LogP6 = N3.frac (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921) (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625) := rfl
  have hBridge2 : q11EdgeS001G003082P00LogP5 = N3.frac (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649) (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625) := rfl
  have hBridge3 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hInt4 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge8 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge10 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge9.trans hBridge8
  have hInt11 : (5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30043599382976375848806799238504831093883636258436455037019961544147613654951708069169323152142873044516389855649 : Int) * (31300436385293571056929 : Int) * (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 : Int) = (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921 : Int) * 5732701788155190904549846684174297180671061981241388000546281972069630117443593872332175052002181161490815391635894775390625 * 5645102996029820273550625 := rfl
  have hBridge15 : (q11EdgeS001G003082P00LogP5 * (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921) (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921 : Int) * 32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 = (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921 : Int) * 32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 := rfl
  have hBridge19 : (q11EdgeS001G003082P00LogP5 * (q11EdgeS001G003082P00LogY ^ 2)) = q11EdgeS001G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00LogY ^ 2) 5 q11EdgeS001G003082P00LogP5 q11EdgeS001G003082P00LogP6 q11EdgeS001G003082P00LogP5_exact hBridge19
def q11EdgeS001G003082P00LogPositive : QI := ⟨((844147905483 : Rat) / 549755813888), ((211036976371 : Rat) / 137438953472)⟩
theorem q11EdgeS001G003082P00LogPositive_exact : logPos q11EdgeS001G003082P00LogArgument q11EdgeS001G003082P00LogK = q11EdgeS001G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P00LogArgument q11EdgeS001G003082P00LogK q11EdgeS001G003082P00LogDown q11EdgeS001G003082P00LogUp q11EdgeS001G003082P00LogY q11EdgeS001G003082P00LogH0 q11EdgeS001G003082P00LogP6 q11EdgeS001G003082P00LogPositive
    q11EdgeS001G003082P00LogDown_exact q11EdgeS001G003082P00LogUp_exact q11EdgeS001G003082P00LogY_exact q11EdgeS001G003082P00LogH0_exact q11EdgeS001G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00LogDown = N3.frac (1276430921199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P00LogUp = N3.frac (79776932575) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G003082P00LogY = N3.frac (176919293423) (2375942548975) := rfl
  have hBridge7 : q11EdgeS001G003082P00LogH0 = N3.frac (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012) (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125) := rfl
  have hBridge8 : q11EdgeS001G003082P00LogP6 = N3.frac (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921) (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276430921199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276430921198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375942548975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375942548974 rfl
  have hInt15 : (0 : Int) * 2375942548975 ≤ (176919293423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176919293423 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176919293423 : Int) * (3980129463600377405100826720145967302748425138346585832870805691640071133801973432748488460806802406173772410552024345185654012 : Int) * (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) = (704161692432242768146572499401383094625112501402288988035924910609688203025703631324880387357208310212240067829275616532540159559185163076 : Int) * 2375942548975 * 3972762339191547296853043752132787946205045953000281884378573406644253671388410553526197311037511544913135066403675079345703125 := rfl
  have hBridge21 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0) = N3.frac (704161692432242768146572499401383094625112501402288988035924910609688203025703631324880387357208310212240067829275616532540159559185163076) (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (704161692432242768146572499401383094625112501402288988035924910609688203025703631324880387357208310212240067829275616532540159559185163076 : Int) * (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) = (1408323384864485536293144998802766189250225002804577976071849821219376406051407262649760774714416620424480135658551233065080319118370326152 : Int) * 1 * 9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) = N3.frac (1408323384864485536293144998802766189250225002804577976071849821219376406051407262649760774714416620424480135658551233065080319118370326152) (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76889521073854641078324225900649629841283437296371956003449237328963168240501515597791193284965682247912093556605874667643387163519226209188519418239593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176919293423 : Int) * (940377771272097235438239424628059069725244094917573722774883103385940686189359628501202904769475570197854666877494198026451290671241921 : Int) * (76889521073854641078324225900649629841283437296371956003449237328963168240501515597791193284965682247912093556605874667643387163519226209188519418239593505859375 : Int) = (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 2375942548975 * 32361692039660376223733234429416736162848546932791668977669808569687310841935554885691633008045420155953959920646517141715428781633436679840087890625 := rfl
  have hBridge31 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) = N3.frac (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583) (76889521073854641078324225900649629841283437296371956003449237328963168240501515597791193284965682247912093556605874667643387163519226209188519418239593505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375942548975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176919293423 : Int) * (176919293423 : Int) * (5645102996029820273550625 : Int) = (31300436385293571056929 : Int) * 2375942548975 * 2375942548975 := rfl
  have hBridge36 : (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) = N3.frac (31300436385293571056929) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G003082P00LogY ^ 2) = (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogY) := pow_two q11EdgeS001G003082P00LogY
  have hBridge38 : (q11EdgeS001G003082P00LogY ^ 2) = N3.frac (31300436385293571056929) (5645102996029820273550625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5645102996029820273550625 - (31300436385293571056929 : Int) * 1) * (5645102996029820273550625 : Int) = (5613802559644526702493696 : Int) * 1 * 5645102996029820273550625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2)) = N3.frac (5613802559644526702493696) (5645102996029820273550625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76889521073854641078324225900649629841283437296371956003449237328963168240501515597791193284965682247912093556605874667643387163519226209188519418239593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5645102996029820273550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76463191285937488371181831376538174428550751758502000281920260142781554735247672370626730493033881198684925309419719137385278721514442588160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5613802559644526702493696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 5645102996029820273550625 * (76463191285937488371181831376538174428550751758502000281920260142781554735247672370626730493033881198684925309419719137385278721514442588160000000000000000000000 : Int) = (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 76889521073854641078324225900649629841283437296371956003449237328963168240501515597791193284965682247912093556605874667643387163519226209188519418239593505859375 * (5613802559644526702493696 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))) = N3.frac (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583) (76463191285937488371181831376538174428550751758502000281920260142781554735247672370626730493033881198684925309419719137385278721514442588160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76463191285937488371181831376538174428550751758502000281920260142781554735247672370626730493033881198684925309419719137385278721514442588160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * (38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 : Int) = (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 1 * 76463191285937488371181831376538174428550751758502000281920260142781554735247672370626730493033881198684925309419719137385278721514442588160000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2)))) = N3.frac (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583) (38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G003082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G003082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G003082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79776932575 : Int) * 1099511627776 - (1276430921199 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276430921199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276430921199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276430921199 : Int) = (1 : Int) * 1099511627776 * (1276430921199 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) / q11EdgeS001G003082P00LogDown) = N3.frac (1) (1276430921199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1408323384864485536293144998802766189250225002804577976071849821219376406051407262649760774714416620424480135658551233065080319118370326152 : Int) * 38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 - (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875) * (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Int) = (62746423990152874674498587072405031113498214225588782646830820702454420791063949103096419553842767940520190536195730707747361484888164984507976747326790890672379 : Int) * 9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 * 38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) = N3.frac (62746423990152874674498587072405031113498214225588782646830820702454420791063949103096419553842767940520190536195730707747361484888164984507976747326790890672379) (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((62746423990152874674498587072405031113498214225588782646830820702454420791063949103096419553842767940520190536195730707747361484888164984507976747326790890672379 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000) * (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Int) = (645749124011249713942711639133251271633125188238510356739651340524650047281622679778952957005069547900540604369762236943566535265686116772964134052603659398402299 : Int) * 420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogK : Rat) * L2.lo)) = N3.frac (645749124011249713942711639133251271633125188238510356739651340524650047281622679778952957005069547900540604369762236943566535265686116772964134052603659398402299) (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1408323384864485536293144998802766189250225002804577976071849821219376406051407262649760774714416620424480135658551233065080319118370326152 : Int) * 38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 + (166370970844154950769084994760298275195696876019020288458844001542462085072809279855274590417370774577664483974409315215621803409682512049217185583 : Int) * 9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875) * (28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000 : Int) = (4183094932677102322390477232088130065558862719176205865206882609920034357273192217931201423866638932100624846215762621759653232654860577612199317506124911250347 : Int) * 9439055078650648425259291768429574285579572059578497789263943933656497269035082197818823913625256081861904324629603654328315258026123046875 * 38231595642968744185590915688269087214275375879251000140960130071390777367623836185313365246516940599342462654709859568692639360757221294080000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) = N3.frac (4183094932677102322390477232088130065558862719176205865206882609920034357273192217931201423866638932100624846215762621759653232654860577612199317506124911250347) (28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276430921199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4183094932677102322390477232088130065558862719176205865206882609920034357273192217931201423866638932100624846215762621759653232654860577612199317506124911250347 : Int) * 1276430921199 + (1 : Int) * 28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000) * (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Int) = (12549284798097201258055206262332293275833254309083895738851128102501197779193546532294653553048638921495550856995432794376208392835999154660597952518374733751041 : Int) * 28036503471510412402766671504730663957135275644784066770037428719019903402924146535896467847445756439517805946787230350374602197888628948992000000000000000000000 * 1276430921199 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) / q11EdgeS001G003082P00LogDown)) = N3.frac (12549284798097201258055206262332293275833254309083895738851128102501197779193546532294653553048638921495550856995432794376208392835999154660597952518374733751041) (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12549284798097201258055206262332293275833254309083895738851128102501197779193546532294653553048638921495550856995432794376208392835999154660597952518374733751041 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000) * (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Int) = (129149824802316569111866035695330603854175249140696594541158043720809027477925517239780080463711539792715012430793408580177149984676312894454077026761080208990977 : Int) * 84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) / q11EdgeS001G003082P00LogDown)) + ((q11EdgeS001G003082P00LogK : Rat) * L2.hi)) = N3.frac (129149824802316569111866035695330603854175249140696594541158043720809027477925517239780080463711539792715012430793408580177149984676312894454077026761080208990977) (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688295810966 : Int) * 420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 ≤ (645749124011249713942711639133251271633125188238510356739651340524650047281622679778952957005069547900540604369762236943566535265686116772964134052603659398402299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264069746534302802445510276769506748960964136111003422691551874350241060324563406796894399946339447057628136334784147324618524701517936950441156111592667190657024 rfl
  have hInt114 : (645749124011249713942711639133251271633125188238510356739651340524650047281622679778952957005069547900540604369762236943566535265686116772964134052603659398402299 : Int) * 1099511627776 < ((1688295810966 : Int)+1) * 420547552072656186041500072570959959357029134671761001550561430785298551043862198038447017711686346592767089201808455255619032968329434234880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156477805538353383595989795801453210396064998560757578859009556435057490719298791241552617765346899535138952867024307931000508266811497284438843888407332809342975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogK : Rat) * L2.lo))) = N3.frac (1688295810966) 1099511627776 := root129_rdn_cert (1688295810966 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688295810968 : Int)-1) * 84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 < (129149824802316569111866035695330603854175249140696594541158043720809027477925517239780080463711539792715012430793408580177149984676312894454077026761080208990977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41960856102709436545432798901074954156258417126705431179018106727922562974333888352909393208050912150688277405449476318735967292495762987969613631767391766577151 rfl
  have hInt118 : (129149824802316569111866035695330603854175249140696594541158043720809027477925517239780080463711539792715012430793408580177149984676312894454077026761080208990977 : Int) * 1099511627776 ≤ (1688295810968 : Int) * 84109510414531237208300014514191991871405826934352200310112286157059710208772439607689403542337269318553417840361691051123806593665886846976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42148654311821800662867215613117037715147409807646769131094179429137147234438551254780010334286357167865140434912214732387839301170123859006386368232608233422848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) / q11EdgeS001G003082P00LogDown)) + ((q11EdgeS001G003082P00LogK : Rat) * L2.hi))) = N3.frac (1688295810968) 1099511627776 := root129_rup_cert (1688295810968 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G003082P00LogPositive.lo = N3.frac (844147905483) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G003082P00LogPositive.hi = N3.frac (211036976371) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688295810966 : Int) * 549755813888 = (844147905483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogK : Rat) * L2.lo))) = q11EdgeS001G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688295810968 : Int) * 137438953472 = (211036976371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P00LogY * q11EdgeS001G003082P00LogP6) / ((1 : Rat) - (q11EdgeS001G003082P00LogY ^ 2))))) + ((q11EdgeS001G003082P00LogUp - q11EdgeS001G003082P00LogDown) / q11EdgeS001G003082P00LogDown)) + ((q11EdgeS001G003082P00LogK : Rat) * L2.hi))) = q11EdgeS001G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G003082P00LogValue : QI := ⟨((844147905483 : Rat) / 549755813888), ((211036976371 : Rat) / 137438953472)⟩
theorem q11EdgeS001G003082P00LogValue_exact : logI q11EdgeS001G003082P00LogArgument = q11EdgeS001G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P00LogArgument q11EdgeS001G003082P00LogK q11EdgeS001G003082P00LogPositive q11EdgeS001G003082P00LogValue q11EdgeS001G003082P00LogK_exact q11EdgeS001G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00LogArgument = N3.frac (454490263821519853914925477849807037760721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (454490263821519853914925477849807037760721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454490263821519853914925477849807037760720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P00LogPositive.lo = N3.frac (844147905483) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082P00LogPositive.hi = N3.frac (211036976371) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G003082P00LogValue.lo = N3.frac (844147905483) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082P00LogValue.hi = N3.frac (211036976371) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844147905483 : Int) * 549755813888 = (844147905483 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082P00LogPositive.lo = q11EdgeS001G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (211036976371 : Int) * 137438953472 = (211036976371 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G003082P00LogPositive.hi = q11EdgeS001G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P00AtanMagnitude : Rat := ((673735681798692112311 : Rat) / 23885034912500000000)
def q11EdgeS001G003082P00AtanReduced : Rat := ((23885034912500000000 : Rat) / 673735681798692112311)
def q11EdgeS001G003082P00AtanRatio : Rat := ((23885034912500000000 : Rat) / 673735681798692112311)
def q11EdgeS001G003082P00AtanDown : Rat := ((38979490511 : Rat) / 1099511627776)
def q11EdgeS001G003082P00AtanUp : Rat := ((2436218157 : Rat) / 68719476736)
def q11EdgeS001G003082P00AtanIndex : Nat := 0
theorem q11EdgeS001G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P00AtanArgument = q11EdgeS001G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P00AtanArgument = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (673735681798692112311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673735681798692112311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P00AtanMagnitude = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673735681798692112311 : Int) * 23885034912500000000 = (673735681798692112311 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082P00AtanArgument = q11EdgeS001G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P00AtanMagnitude = q11EdgeS001G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P00AtanMagnitude = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (673735681798692112311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649850646886192112310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (673735681798692112311 : Int) = (23885034912500000000 : Int) * 1 * (673735681798692112311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P00AtanMagnitude) = N3.frac (23885034912500000000) (673735681798692112311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P00AtanReduced = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hInt14 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 673735681798692112311 = (23885034912500000000 : Int) * 673735681798692112311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P00AtanMagnitude) = q11EdgeS001G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P00AtanIndex_exact : atIdx q11EdgeS001G003082P00AtanReduced = q11EdgeS001G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P00AtanReduced = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673735681798692112311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673735681798692112310 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 673735681798692112311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482655402498692112310 rfl
  have hBridge13 : q11EdgeS001G003082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P00AtanIndex]
theorem q11EdgeS001G003082P00AtanRatio_exact : (q11EdgeS001G003082P00AtanReduced - (q11EdgeS001G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P00AtanReduced * ((q11EdgeS001G003082P00AtanIndex : Rat) / 4)) = q11EdgeS001G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P00AtanReduced = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 673735681798692112311) * (673735681798692112311 : Int) = (23885034912500000000 : Int) * 673735681798692112311 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P00AtanReduced - ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (673735681798692112311) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673735681798692112311 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P00AtanReduced * ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P00AtanReduced * ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (673735681798692112311 : Int) = (23885034912500000000 : Int) * 673735681798692112311 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P00AtanReduced - ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P00AtanReduced * ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (673735681798692112311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P00AtanRatio = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hInt35 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673735681798692112311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 673735681798692112311 = (23885034912500000000 : Int) * 673735681798692112311 := rfl
  have hBridge38 : ((q11EdgeS001G003082P00AtanReduced - ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P00AtanReduced * ((q11EdgeS001G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P00AtanDown_exact : rdn q11EdgeS001G003082P00AtanRatio = q11EdgeS001G003082P00AtanDown := by
  have hBridge1 : q11EdgeS001G003082P00AtanRatio = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hInt2 : 0 < (673735681798692112311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38979490511 : Int) * 673735681798692112311 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535230125562829219079 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((38979490511 : Int)+1) * 673735681798692112311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138505556235862893231 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P00AtanRatio) = N3.frac (38979490511) 1099511627776 := root129_rdn_cert (38979490511 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38979490511 : Int) * 1099511627776 = (38979490511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P00AtanRatio) = q11EdgeS001G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P00AtanUp_exact : rup q11EdgeS001G003082P00AtanRatio = q11EdgeS001G003082P00AtanUp := by
  have hBridge1 : q11EdgeS001G003082P00AtanRatio = N3.frac (23885034912500000000) (673735681798692112311) := rfl
  have hInt2 : 0 < (673735681798692112311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38979490512 : Int)-1) * 673735681798692112311 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535230125562829219078 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (38979490512 : Int) * 673735681798692112311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138505556235862893232 rfl
  have hBridge5 : (rup q11EdgeS001G003082P00AtanRatio) = N3.frac (38979490512) 1099511627776 := root129_rup_cert (38979490512 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P00AtanUp = N3.frac (2436218157) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38979490512 : Int) * 68719476736 = (2436218157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P00AtanRatio) = q11EdgeS001G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P00AtanH0 : Rat := ((8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G003082P00AtanH1 : Rat := ((2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G003082P00AtanH2 : Rat := ((1223326889024792442282636607515087456864289080410559520864158758935149454693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G003082P00AtanH3 : Rat := ((144547370647299883054910607912431120554385181689215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G003082P00AtanH4 : Rat := ((13284509409636446670397847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P00AtanP1 : Rat := ((1519400680497139041121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082P00AtanP2 : Rat := ((2308578427895169194514737950766707328936641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082P00AtanP3 : Rat := ((3507655634324935508857175164085856394694065400593884843302614561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082P00AtanP4 : Rat := ((5329534357742930911744709420204582048094889846203134820156192664697058621687792362881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082P00AtanP5 : Rat := ((8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082P00AtanP6 : Rat := ((12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082P00AtanH6_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 6 0 = q11EdgeS001G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P00AtanH5_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 5 1 = q11EdgeS001G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1519400680497139041121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH6)) = q11EdgeS001G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 5 0 q11EdgeS001G003082P00AtanH6 q11EdgeS001G003082P00AtanH5 q11EdgeS001G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4887e2025c8c2b3b : q11EdgeS001G003082P00AtanH4 = N3.frac (13284509409636446670397847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanH4_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 4 2 = q11EdgeS001G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH4 = N3.frac (13284509409636446670397847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4887e2025c8c2b3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1519400680497139041121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1519400680497139041121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH5) = N3.frac (-1519400680497139041121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1519400680497139041121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284509409636446670397847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH5)) = N3.frac (13284509409636446670397847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284509409636446670397847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284509409636446670397847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH5)) = q11EdgeS001G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 4 1 q11EdgeS001G003082P00AtanH5 q11EdgeS001G003082P00AtanH4 q11EdgeS001G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5e92fe3fa42d1c5 : q11EdgeS001G003082P00AtanH3 = N3.frac (144547370647299883054910607912431120554385181689215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanH3_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 3 3 = q11EdgeS001G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH3 = N3.frac (144547370647299883054910607912431120554385181689215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5e92fe3fa42d1c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH4 = N3.frac (13284509409636446670397847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4887e2025c8c2b3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1519400680497139041121 : Int) * (13284509409636446670397847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20184492637072263893455789497271198793162866487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH4) = N3.frac (-20184492637072263893455789497271198793162866487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20184492637072263893455789497271198793162866487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144547370647299883054910607912431120554385181689215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH4)) = N3.frac (144547370647299883054910607912431120554385181689215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144547370647299883054910607912431120554385181689215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144547370647299883054910607912431120554385181689215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH4)) = q11EdgeS001G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 3 2 q11EdgeS001G003082P00AtanH4 q11EdgeS001G003082P00AtanH3 q11EdgeS001G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba402aab1aa12b9f : q11EdgeS001G003082P00AtanH2 = N3.frac (1223326889024792442282636607515087456864289080410559520864158758935149454693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanH2_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 2 4 = q11EdgeS001G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH2 = N3.frac (1223326889024792442282636607515087456864289080410559520864158758935149454693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba402aab1aa12b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH3 = N3.frac (144547370647299883054910607912431120554385181689215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5e92fe3fa42d1c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1519400680497139041121 : Int) * (144547370647299883054910607912431120554385181689215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-219625373325579623717712099951014920831452024848883422822867712127210015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH3) = N3.frac (-219625373325579623717712099951014920831452024848883422822867712127210015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-219625373325579623717712099951014920831452024848883422822867712127210015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223326889024792442282636607515087456864289080410559520864158758935149454693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH3)) = N3.frac (1223326889024792442282636607515087456864289080410559520864158758935149454693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223326889024792442282636607515087456864289080410559520864158758935149454693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223326889024792442282636607515087456864289080410559520864158758935149454693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH3)) = q11EdgeS001G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 2 3 q11EdgeS001G003082P00AtanH3 q11EdgeS001G003082P00AtanH2 q11EdgeS001G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4dd0a2d2e234ab36 : q11EdgeS001G003082P00AtanH1 = N3.frac (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanH1_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 1 5 = q11EdgeS001G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH1 = N3.frac (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dd0a2d2e234ab36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH2 = N3.frac (1223326889024792442282636607515087456864289080410559520864158758935149454693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba402aab1aa12b9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1519400680497139041121 : Int) * (1223326889024792442282636607515087456864289080410559520864158758935149454693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1858723707654717730250420107203754691746814497338345938044133431159527236075506982168904053430853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH2) = N3.frac (-1858723707654717730250420107203754691746814497338345938044133431159527236075506982168904053430853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1858723707654717730250420107203754691746814497338345938044133431159527236075506982168904053430853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH2)) = N3.frac (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH2)) = q11EdgeS001G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 1 4 q11EdgeS001G003082P00AtanH2 q11EdgeS001G003082P00AtanH1 q11EdgeS001G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e05985409ffdc3f : q11EdgeS001G003082P00AtanH0 = N3.frac (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanH0_exact : hsum (-q11EdgeS001G003082P00AtanDown ^ 2) 0 6 = q11EdgeS001G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge8 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (-1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P00AtanH0 = N3.frac (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e05985409ffdc3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P00AtanH1 = N3.frac (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dd0a2d2e234ab36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1519400680497139041121 : Int) * (2465206302780996427435999650518628937674376908824595603350788923603504256040564328294352306358314427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3745636134011282160453818685074226683425048194267431168640402470490036077090041377837630756688363019060337625684600552667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH1) = N3.frac (-3745636134011282160453818685074226683425048194267431168640402470490036077090041377837630756688363019060337625684600552667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3745636134011282160453818685074226683425048194267431168640402470490036077090041377837630756688363019060337625684600552667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH1)) = N3.frac (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P00AtanDown ^ 2)) * q11EdgeS001G003082P00AtanH1)) = q11EdgeS001G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P00AtanDown ^ 2) 0 5 q11EdgeS001G003082P00AtanH1 q11EdgeS001G003082P00AtanH0 q11EdgeS001G003082P00AtanH1_exact hBridge33
theorem q11EdgeS001G003082P00AtanP0_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23efc2363f9e45ce : q11EdgeS001G003082P00AtanP1 = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP1_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP1 = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23efc2363f9e45ce
  have hBridge2 : q11EdgeS001G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP0 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1519400680497139041121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1519400680497139041121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP0 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 0 q11EdgeS001G003082P00AtanP0 q11EdgeS001G003082P00AtanP1 q11EdgeS001G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db34f3ed46980292 : q11EdgeS001G003082P00AtanP2 = N3.frac (2308578427895169194514737950766707328936641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP2_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP2 = N3.frac (2308578427895169194514737950766707328936641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db34f3ed46980292
  have hBridge2 : q11EdgeS001G003082P00AtanP1 = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23efc2363f9e45ce
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1519400680497139041121 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2308578427895169194514737950766707328936641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP1 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (2308578427895169194514737950766707328936641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2308578427895169194514737950766707328936641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2308578427895169194514737950766707328936641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP1 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 1 q11EdgeS001G003082P00AtanP1 q11EdgeS001G003082P00AtanP2 q11EdgeS001G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_380dcfb2ac2aedb0 : q11EdgeS001G003082P00AtanP3 = N3.frac (3507655634324935508857175164085856394694065400593884843302614561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP3_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP3 = N3.frac (3507655634324935508857175164085856394694065400593884843302614561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_380dcfb2ac2aedb0
  have hBridge2 : q11EdgeS001G003082P00AtanP2 = N3.frac (2308578427895169194514737950766707328936641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db34f3ed46980292
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2308578427895169194514737950766707328936641 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3507655634324935508857175164085856394694065400593884843302614561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP2 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (3507655634324935508857175164085856394694065400593884843302614561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3507655634324935508857175164085856394694065400593884843302614561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3507655634324935508857175164085856394694065400593884843302614561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP2 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 2 q11EdgeS001G003082P00AtanP2 q11EdgeS001G003082P00AtanP3 q11EdgeS001G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_424fc7e5d307cefc : q11EdgeS001G003082P00AtanP4 = N3.frac (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP4_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP4 = N3.frac (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_424fc7e5d307cefc
  have hBridge2 : q11EdgeS001G003082P00AtanP3 = N3.frac (3507655634324935508857175164085856394694065400593884843302614561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_380dcfb2ac2aedb0
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3507655634324935508857175164085856394694065400593884843302614561 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP3 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP3 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 3 q11EdgeS001G003082P00AtanP3 q11EdgeS001G003082P00AtanP4 q11EdgeS001G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebca4cb7b0eee7d9 : q11EdgeS001G003082P00AtanP5 = N3.frac (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP5_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP5 = N3.frac (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebca4cb7b0eee7d9
  have hBridge2 : q11EdgeS001G003082P00AtanP4 = N3.frac (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_424fc7e5d307cefc
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5329534357742930911744709420204582048094889846203134820156192664697058621687792362881 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP4 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP4 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 4 q11EdgeS001G003082P00AtanP4 q11EdgeS001G003082P00AtanP5 q11EdgeS001G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39b99ce41d0f8b8c : q11EdgeS001G003082P00AtanP6 = N3.frac (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanP6_exact : (q11EdgeS001G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P00AtanP6 = N3.frac (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39b99ce41d0f8b8c
  have hBridge2 : q11EdgeS001G003082P00AtanP5 = N3.frac (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebca4cb7b0eee7d9
  have hBridge3 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38979490511 : Int) * (38979490511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1519400680497139041121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P00AtanDown ^ 2) = (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanDown) := pow_two q11EdgeS001G003082P00AtanDown
  have hBridge10 : (q11EdgeS001G003082P00AtanDown ^ 2) = N3.frac (1519400680497139041121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8097698129887492092727676734742162821296450119886602306838542448028459268569924054995193148994007213029601 : Int) * (1519400680497139041121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P00AtanP5 * (q11EdgeS001G003082P00AtanDown ^ 2)) = N3.frac (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P00AtanP5 * (q11EdgeS001G003082P00AtanDown ^ 2)) = q11EdgeS001G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P00AtanDown ^ 2) 5 q11EdgeS001G003082P00AtanP5 q11EdgeS001G003082P00AtanP6 q11EdgeS001G003082P00AtanP5_exact hBridge19
def q11EdgeS001G003082P00AtanSeries : QI := ⟨((421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Rat) / (3465 * 2 ^ 520)), ((421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G003082P00AtanShifted : QI := ⟨((421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Rat) / (3465 * 2 ^ 520)), ((421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G003082P00AtanPositive : QI := ⟨((348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Rat) / (66089630126953125 * 2 ^ 520)), ((348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G003082P00AtanValue : QI := ⟨((1688145653415 : Rat) / 1099511627776), ((1688145653417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d719414cf1cd7553 : q11EdgeS001G003082P00AtanSeries.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2de0fbb8bf4405f1 : q11EdgeS001G003082P00AtanSeries.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanSeries_exact : atser q11EdgeS001G003082P00AtanRatio = q11EdgeS001G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P00AtanRatio q11EdgeS001G003082P00AtanDown q11EdgeS001G003082P00AtanUp q11EdgeS001G003082P00AtanH0 q11EdgeS001G003082P00AtanP6 q11EdgeS001G003082P00AtanSeries
    q11EdgeS001G003082P00AtanDown_exact q11EdgeS001G003082P00AtanUp_exact q11EdgeS001G003082P00AtanH0_exact q11EdgeS001G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00AtanDown = N3.frac (38979490511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P00AtanUp = N3.frac (2436218157) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G003082P00AtanH0 = N3.frac (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e05985409ffdc3f
  have hBridge7 : q11EdgeS001G003082P00AtanP6 = N3.frac (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39b99ce41d0f8b8c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38979490511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38979490511 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38979490511 : Int) * (8943750191437126980997306112305361917869005523958992040789594267942853974211264698013883518358989222906344153259885463995173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (348622825719877924608886570921169155211995662162166113407082514714818467978026631005541453150133514705829105763694035160746678103303403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) = N3.frac (348622825719877924608886570921169155211995662162166113407082514714818467978026631005541453150133514705829105763694035160746678103303403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38979490511 : Int) * (12303648049011465692764637816177528644636323885890758358581681009819685285595569454403910924952938267757149851189573418529222721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (479589932377126089901321241112043740095032277956001462220928570340695320410878824531578693060492290329608599876849039129697668629425100431 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) = N3.frac (479589932377126089901321241112043740095032277956001462220928570340695320410878824531578693060492290329608599876849039129697668629425100431) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (479589932377126089901321241112043740095032277956001462220928570340695320410878824531578693060492290329608599876849039129697668629425100431 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36891533259778929992409326239387980007310175227384727863148351564668870800836832656275284081576330025354507682834541471515205279186546187 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat)) = N3.frac (36891533259778929992409326239387980007310175227384727863148351564668870800836832656275284081576330025354507682834541471515205279186546187) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((348622825719877924608886570921169155211995662162166113407082514714818467978026631005541453150133514705829105763694035160746678103303403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (36891533259778929992409326239387980007310175227384727863148351564668870800836832656275284081576330025354507682834541471515205279186546187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) - ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat))) = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((348622825719877924608886570921169155211995662162166113407082514714818467978026631005541453150133514705829105763694035160746678103303403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (36891533259778929992409326239387980007310175227384727863148351564668870800836832656275284081576330025354507682834541471515205279186546187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (421459135319771444371591211932864737259473990012377568267335327722294818952841779508294236920664581328482356455182696601575322209946206235614946705938888454883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) + ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat))) = N3.frac (421459135319771444371591211932864737259473990012377568267335327722294818952841779508294236920664581328482356455182696601575322209946206235614946705938888454883) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2436218157 : Int) * 1099511627776 - (38979490511 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082P00AtanUp - q11EdgeS001G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((421459135319771444371591211932864737259473990012377568267335327722294818952841779508294236920664581328482356455182696601575322209946206235614946705938888454883 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) + ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P00AtanUp - q11EdgeS001G003082P00AtanDown)) = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P00AtanSeries.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d719414cf1cd7553
  have hBridge52 : q11EdgeS001G003082P00AtanSeries.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de0fbb8bf4405f1
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) - ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat))) = q11EdgeS001G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanH0) + ((q11EdgeS001G003082P00AtanDown * q11EdgeS001G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P00AtanUp - q11EdgeS001G003082P00AtanDown)) = q11EdgeS001G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_305589e2847492b5 : q11EdgeS001G003082P00AtanShifted.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65c3c489f69c101f : q11EdgeS001G003082P00AtanShifted.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanShifted_exact : atanS q11EdgeS001G003082P00AtanReduced = q11EdgeS001G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P00AtanReduced q11EdgeS001G003082P00AtanRatio q11EdgeS001G003082P00AtanIndex q11EdgeS001G003082P00AtanSeries q11EdgeS001G003082P00AtanShifted
    q11EdgeS001G003082P00AtanIndex_exact q11EdgeS001G003082P00AtanRatio_exact q11EdgeS001G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00AtanSeries.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d719414cf1cd7553
  have hBridge5 : q11EdgeS001G003082P00AtanSeries.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de0fbb8bf4405f1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P00AtanSeries.lo) = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P00AtanSeries.hi) = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P00AtanShifted.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_305589e2847492b5
  have hBridge17 : q11EdgeS001G003082P00AtanShifted.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c3c489f69c101f
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P00AtanSeries.lo) = q11EdgeS001G003082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P00AtanSeries.hi) = q11EdgeS001G003082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3016f0ed6644ff21 : q11EdgeS001G003082P00AtanPositive.lo = N3.frac (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_250a3c7011ff4acc : q11EdgeS001G003082P00AtanPositive.hi = N3.frac (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P00AtanPositive_exact : atanP q11EdgeS001G003082P00AtanMagnitude = q11EdgeS001G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P00AtanMagnitude q11EdgeS001G003082P00AtanReduced q11EdgeS001G003082P00AtanShifted q11EdgeS001G003082P00AtanPositive
    q11EdgeS001G003082P00AtanReduced_exact q11EdgeS001G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00AtanMagnitude = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (673735681798692112311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649850646886192112310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P00AtanShifted.lo = N3.frac (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_305589e2847492b5
  have hBridge24 : q11EdgeS001G003082P00AtanShifted.hi = N3.frac (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c3c489f69c101f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (421459135330588303098436125014601971660707311261796460831669452760021797817943692583304724794381441975597356135251496917910996158278933471343680614525183914723 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P00AtanShifted.hi) = N3.frac (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (421459135319771444115932886442596752412077359173418866816675813396518654861223703165138962270865331020494637769858729525868583967902833838014574121176123378973 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P00AtanShifted.lo) = N3.frac (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P00AtanPositive.lo = N3.frac (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3016f0ed6644ff21
  have hBridge46 : q11EdgeS001G003082P00AtanPositive.hi = N3.frac (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_250a3c7011ff4acc
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P00AtanShifted.hi) = q11EdgeS001G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P00AtanShifted.lo) = q11EdgeS001G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P00AtanValue_exact : atanI q11EdgeS001G003082P00AtanArgument = q11EdgeS001G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P00AtanArgument q11EdgeS001G003082P00AtanMagnitude q11EdgeS001G003082P00AtanPositive q11EdgeS001G003082P00AtanValue
    q11EdgeS001G003082P00AtanMagnitude_exact q11EdgeS001G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00AtanArgument = N3.frac (673735681798692112311) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (673735681798692112311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673735681798692112311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P00AtanPositive.lo = N3.frac (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3016f0ed6644ff21
  have hBridge10 : q11EdgeS001G003082P00AtanPositive.hi = N3.frac (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_250a3c7011ff4acc
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1688145653415 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110878045172432493944531615275346014177483312479923456273215313051633841120805623947794530733963841063384462997614390926132867952908595190700837983973026732316365288441380864 rfl
  have hInt13 : (348290119997647054156015375422163823776455181380948997252281907189956633757122493446459043179771147579841864314764431591489002738719961139398024045612121062367643843328838889 : Int) * 1099511627776 < ((1688145653415 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115967923954770137647382430714806607071129981310860933637976778757428230970038322705616086664221317027171984212425521994805887925721262547894828977970730067683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P00AtanPositive.lo) = N3.frac (1688145653415) 1099511627776 := root129_rdn_cert (1688145653415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1688145653417 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110878051781075083977570502177302680079876670405138515339807944517813606240814706733688942205372521415028290607097842531522285184786092210087880902514270340452188709084725247 rfl
  have hInt17 : (348290119997853369369065636887291513632119638087194804189682536665569169730968920012265632885232617354214239636202698678939664235603445075060783363284785818432562790931526423 : Int) * 1099511627776 ≤ (1688145653417 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115967917346127547614343543812849941168736623385645874571384147291248465850029239919721675192812636675528156602942070389416470693843765528507786059429486459547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G003082P00AtanPositive.hi) = N3.frac (1688145653417) 1099511627776 := root129_rup_cert (1688145653417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P00AtanValue.lo = N3.frac (1688145653415) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082P00AtanValue.hi = N3.frac (1688145653417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688145653415 : Int) * 1099511627776 = (1688145653415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P00AtanPositive.lo) = q11EdgeS001G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688145653417 : Int) * 1099511627776 = (1688145653417 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P00AtanPositive.hi) = q11EdgeS001G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P00 : EV := ⟨⟨((-421054897403 : Rat) / 1099511627776), ((-52631862175 : Rat) / 137438953472)⟩, ⟨((844147905483 : Rat) / 1099511627776), ((211036976371 : Rat) / 274877906944)⟩, ⟨((1688145653415 : Rat) / 1099511627776), ((1688145653417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082P00AtU_exact : edge q11EdgeS001G003082P00U q11EdgeS001G003082Y = q11EdgeS001G003082P00 := by
  refine q11Edge082_exact q11EdgeS001G003082P00U q11EdgeS001G003082Y q11EdgeS001G003082P00LogArgument q11EdgeS001G003082P00AtanArgument q11EdgeS001G003082P00LogValue q11EdgeS001G003082P00AtanValue q11EdgeS001G003082P00
    q11EdgeS001G003082P00LogArgument_exact q11EdgeS001G003082P00AtanArgument_exact q11EdgeS001G003082P00LogValue_exact q11EdgeS001G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P00U = N3.frac (673735681798692112311) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (673735681798692112311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673735681798692112311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P00LogValue.lo = N3.frac (844147905483) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082P00LogValue.hi = N3.frac (211036976371) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844147905483 : Int) * (1099511627776 : Int) = (844147905483 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) = N3.frac (844147905483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (211036976371 : Int) * (274877906944 : Int) = (211036976371 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) = N3.frac (211036976371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P00AtanValue.lo = N3.frac (1688145653415) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082P00AtanValue.hi = N3.frac (1688145653417) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844147905483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255363722293 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255363722293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20234126309056480589863976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673735681798692112311 : Int) * (-255363722293 : Int) * (20234126309056480589863976960000 : Int) = (-10120450090925072194046810026419 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-10120450090925072194046810026419) (20234126309056480589863976960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9727945340892538745126912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1688145653415 : Int) * (9727945340892538745126912 : Int) = (1140311591323597280859375 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.lo) = N3.frac (1140311591323597280859375) (9727945340892538745126912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20234126309056480589863976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9727945340892538745126912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (20234126309056480589863976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10120450090925072194046810026419 : Int) * 9727945340892538745126912 + (1140311591323597280859375 : Int) * 20234126309056480589863976960000) * (20234126309056480589863976960000 : Int) = (-7748601980971989849859310026419 : Int) * 20234126309056480589863976960000 * 9727945340892538745126912 := rfl
  have hBridge57 : ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.lo)) = N3.frac (-7748601980971989849859310026419) (20234126309056480589863976960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((211036976371 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63840930573 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-63840930573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673735681798692112311 : Int) * (-63840930573 : Int) * (85995036813490042506921902080000 : Int) = (-43011912886263122904249269584203 : Int) * 312848121442548445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-43011912886263122904249269584203) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1688145653417 : Int) * (2149875920337251062673047552 : Int) = (252008861682813562006328125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.hi) = N3.frac (252008861682813562006328125) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-43011912886263122904249269584203 : Int) * 2149875920337251062673047552 + (252008861682813562006328125 : Int) * 85995036813490042506921902080000) * (85995036813490042506921902080000 : Int) = (-32931558418950580423996144584203 : Int) * 85995036813490042506921902080000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.hi)) = N3.frac (-32931558418950580423996144584203) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20234126309056480589863976960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-421054897403 : Int) * 20234126309056480589863976960000 ≤ (-7748601980971989849859310026419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12268766016877928882163580665856 rfl
  have hInt80 : (-7748601980971989849859310026419 : Int) * 1099511627776 < ((-421054897403 : Int)+1) * 20234126309056480589863976960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7965360292178551707700396294143 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.lo))) = N3.frac (-421054897403) 1099511627776 := root129_rdn_cert (-421054897403 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85995036813490042506921902080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-421054897400 : Int)-1) * 85995036813490042506921902080000 < (-32931558418950580423996144584203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78478172799129130088881268457471 rfl
  have hInt84 : (-32931558418950580423996144584203 : Int) * 1099511627776 ≤ (-421054897400 : Int) * 85995036813490042506921902080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7516864014360912418040633622528 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.hi))) = N3.frac (-421054897400) 1099511627776 := root129_rup_cert (-421054897400 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P00.g.lo = N3.frac (-421054897403) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-421054897403 : Int) * 1099511627776 = (-421054897403 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.lo))) = q11EdgeS001G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P00.g.hi = N3.frac (-52631862175) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-421054897400 : Int) * 137438953472 = (-52631862175 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P00AtanValue.hi))) = q11EdgeS001G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P00.l.lo = N3.frac (844147905483) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844147905483 : Int) * 1099511627776 = (844147905483 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.lo) = q11EdgeS001G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P00.l.hi = N3.frac (211036976371) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (211036976371 : Int) * 274877906944 = (211036976371 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P00LogValue.hi) = q11EdgeS001G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P00.a.lo = N3.frac (1688145653415) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688145653415 : Int) * 1099511627776 = (1688145653415 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082P00AtanValue.lo = q11EdgeS001G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P00.a.hi = N3.frac (1688145653417) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688145653417 : Int) * 1099511627776 = (1688145653417 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082P00AtanValue.hi = q11EdgeS001G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P00_exact : edge (q11EdgeS001G003082X - pinnedEdge 0) q11EdgeS001G003082Y = q11EdgeS001G003082P00 := by
  rw [q11EdgeS001G003082P00U_exact]
  exact q11EdgeS001G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
