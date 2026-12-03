/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P05U : Rat := ((929270627672898157093 : Rat) / 652169695988199222500)
def q11EdgeS003G033082P05LogArgument : Rat := ((952594276162904328345861394441155706210649 : Rat) / 425325312365340197050661978349604506250000)
def q11EdgeS003G033082P05AtanArgument : Rat := ((929270627672898157093 : Rat) / 298413097412500000000)
theorem q11EdgeS003G033082P05U_exact : q11EdgeS003G033082X - pinnedEdge 5 = q11EdgeS003G033082P05U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (28 : Int) * 1304339391976398445000) * (652169695988199222500 : Int) = (929270627672898157093 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 5) = N3.frac (929270627672898157093) (652169695988199222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P05U = N3.frac (929270627672898157093) (652169695988199222500) := rfl
  have hInt9 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (929270627672898157093 : Int) * 652169695988199222500 = (929270627672898157093 : Int) * 652169695988199222500 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 5) = q11EdgeS003G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P05LogArgument_exact : q11EdgeS003G033082P05U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P05LogArgument := by
  have hBridge1 : q11EdgeS003G033082P05U = N3.frac (929270627672898157093) (652169695988199222500) := rfl
  have hInt2 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929270627672898157093 : Int) * (929270627672898157093 : Int) * (425325312365340197050661978349604506250000 : Int) = (863543899455582114150705144441155706210649 : Int) * 652169695988199222500 * 652169695988199222500 := rfl
  have hBridge6 : (q11EdgeS003G033082P05U * q11EdgeS003G033082P05U) = N3.frac (863543899455582114150705144441155706210649) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05U ^ 2) = (q11EdgeS003G033082P05U * q11EdgeS003G033082P05U) := pow_two q11EdgeS003G033082P05U
  have hBridge8 : (q11EdgeS003G033082P05U ^ 2) = N3.frac (863543899455582114150705144441155706210649) (425325312365340197050661978349604506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((863543899455582114150705144441155706210649 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 425325312365340197050661978349604506250000) * (425325312365340197050661978349604506250000 : Int) = (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P05U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P05LogArgument = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := rfl
  have hInt23 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 = (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P05U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P05AtanArgument_exact : q11EdgeS003G033082P05U / q11EdgeS003G033082Y = q11EdgeS003G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P05U = N3.frac (929270627672898157093) (652169695988199222500) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (929270627672898157093 : Int) * 260867878395279689 * (298413097412500000000 : Int) = (929270627672898157093 : Int) * 652169695988199222500 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P05U / q11EdgeS003G033082Y) = N3.frac (929270627672898157093) (298413097412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P05AtanArgument = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hInt10 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929270627672898157093 : Int) * 298413097412500000000 = (929270627672898157093 : Int) * 298413097412500000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P05U / q11EdgeS003G033082Y) = q11EdgeS003G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P05LogK : Int := 1
def q11EdgeS003G033082P05LogDown : Rat := ((307819818367 : Rat) / 274877906944)
def q11EdgeS003G033082P05LogUp : Rat := ((1231279273469 : Rat) / 1099511627776)
def q11EdgeS003G033082P05LogY : Rat := ((32941911423 : Rat) / 582697725311)
theorem q11EdgeS003G033082P05LogK_exact : logRed q11EdgeS003G033082P05LogArgument = q11EdgeS003G033082P05LogK := by
  have hBridge1 : q11EdgeS003G033082P05LogArgument = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := rfl
  have hInt2 : (425325312365340197050661978349604506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-137785518241940605552773121441431060508151 : Int) * 952594276162904328345861394441155706210649 + (308596013920444811786304230599269884717054 : Int) * 425325312365340197050661978349604506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P05LogArgument.num = (952594276162904328345861394441155706210649 : Int) ∧ q11EdgeS003G033082P05LogArgument.den = (425325312365340197050661978349604506250000 : Nat) := N3.canonical hInt2 (-137785518241940605552773121441431060508151) (308596013920444811786304230599269884717054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 952594276162904328345861394441155706210649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (952594276162904328345861394441155706210649 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 952594276162904328345861394441155706210649 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 425325312365340197050661978349604506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (425325312365340197050661978349604506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 425325312365340197050661978349604506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (850650624730680394101323956699209012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (952594276162904328345861394441155706210649 : Int) * 1 * (850650624730680394101323956699209012500000 : Int) = (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P05LogArgument / pow2z (1 : Int)) = N3.frac (952594276162904328345861394441155706210649) (850650624730680394101323956699209012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (850650624730680394101323956699209012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850650624730680394101323956699209012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (952594276162904328345861394441155706210649 : Int) * 3 ≤ (4 : Int) * 850650624730680394101323956699209012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544819670434008591367711643473368931368053 rfl
  have hBridge42 : (q11EdgeS003G033082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (850650624730680394101323956699209012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850650624730680394101323956699209012499999 rfl
  have hInt45 : (2 : Int) * 850650624730680394101323956699209012500000 ≤ (952594276162904328345861394441155706210649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156481579027352196834936269925049093631947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 952594276162904328345861394441155706210649 : Int) - (Nat.log2 425325312365340197050661978349604506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G033082P05LogDown_exact : rdn (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK) = q11EdgeS003G033082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogArgument = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := rfl
  have hInt10 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (850650624730680394101323956699209012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (952594276162904328345861394441155706210649 : Int) * 1 * (850650624730680394101323956699209012500000 : Int) = (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK) = N3.frac (952594276162904328345861394441155706210649) (850650624730680394101323956699209012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (850650624730680394101323956699209012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1231279273468 : Int) * 850650624730680394101323956699209012500000 ≤ (952594276162904328345861394441155706210649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482944588923965133367144061063784385386624 rfl
  have hInt18 : (952594276162904328345861394441155706210649 : Int) * 1099511627776 < ((1231279273468 : Int)+1) * 850650624730680394101323956699209012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367706035806715260734179895635424627113375 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK)) = N3.frac (1231279273468) 1099511627776 := root129_rdn_cert (1231279273468 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P05LogDown = N3.frac (307819818367) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1231279273468 : Int) * 274877906944 = (307819818367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK)) = q11EdgeS003G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P05LogUp_exact : rup (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK) = q11EdgeS003G033082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogArgument = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := rfl
  have hInt10 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (850650624730680394101323956699209012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (952594276162904328345861394441155706210649 : Int) * 1 * (850650624730680394101323956699209012500000 : Int) = (952594276162904328345861394441155706210649 : Int) * 425325312365340197050661978349604506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK) = N3.frac (952594276162904328345861394441155706210649) (850650624730680394101323956699209012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (850650624730680394101323956699209012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1231279273469 : Int)-1) * 850650624730680394101323956699209012500000 < (952594276162904328345861394441155706210649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482944588923965133367144061063784385386623 rfl
  have hInt18 : (952594276162904328345861394441155706210649 : Int) * 1099511627776 ≤ (1231279273469 : Int) * 850650624730680394101323956699209012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367706035806715260734179895635424627113376 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK)) = N3.frac (1231279273469) 1099511627776 := root129_rup_cert (1231279273469 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P05LogUp = N3.frac (1231279273469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1231279273469 : Int) * 1099511627776 = (1231279273469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P05LogArgument / pow2z q11EdgeS003G033082P05LogK)) = q11EdgeS003G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P05LogY_exact : logCoordinate q11EdgeS003G033082P05LogDown = q11EdgeS003G033082P05LogY := by
  have hBridge1 : q11EdgeS003G033082P05LogDown = N3.frac (307819818367) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((307819818367 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (32941911423 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P05LogDown - (1 : Rat)) = N3.frac (32941911423) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((307819818367 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (582697725311 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P05LogDown + (1 : Rat)) = N3.frac (582697725311) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32941911423 : Int) * 274877906944 * (582697725311 : Int) = (32941911423 : Int) * 274877906944 * (582697725311 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P05LogDown - (1 : Rat)) / (q11EdgeS003G033082P05LogDown + (1 : Rat))) = N3.frac (32941911423) (582697725311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P05LogDown = ((q11EdgeS003G033082P05LogDown - (1 : Rat)) / (q11EdgeS003G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P05LogDown = N3.frac (32941911423) (582697725311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt23 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32941911423 : Int) * 582697725311 = (32941911423 : Int) * 582697725311 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P05LogDown = q11EdgeS003G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P05LogH0 : Rat := ((1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692 : Rat) / 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385)
def q11EdgeS003G033082P05LogH1 : Rat := ((5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649 : Rat) / 15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555)
def q11EdgeS003G033082P05LogH2 : Rat := ((3020949314379559924541303808617991874280551167119174231473263272414053472 : Rat) / 15070257252732150648635073467065251125754276424332147488955344424582393985)
def q11EdgeS003G033082P05LogH3 : Rat := ((1271297000859676406162997342693131057998342729015 : Rat) / 8876954954522810231127248981352005432980819591757)
def q11EdgeS003G033082P05LogH4 : Rat := ((3744669555662556711478292 : Rat) / 33614127269178747394625379)
def q11EdgeS003G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P05LogP1 : Rat := ((1085169528200777884929 : Rat) / 339536639082613610046721)
def q11EdgeS003G033082P05LogP2 : Rat := ((1177592904935498869282794246100562765335041 : Rat) / 115285129279517015988665571186389680947802851841)
def q11EdgeS003G033082P05LogP3 : Rat := ((1277887937061438791184489958706134012496163301691228892029497089 : Rat) / 39143525331771819866584606407961691235725393309953629841442453050863361)
def q11EdgeS003G033082P05LogP4 : Rat := ((1386725049754426877210042281429491321583863768394600181944566583720002523808982471681 : Rat) / 13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281)
def q11EdgeS003G033082P05LogP5 : Rat := ((1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649 : Rat) / 4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601)
def q11EdgeS003G033082P05LogP6 : Rat := ((1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921 : Rat) / 1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321)
theorem q11EdgeS003G033082P05LogH6_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 6 0 = q11EdgeS003G033082P05LogH6 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P05LogH5_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 5 1 = q11EdgeS003G033082P05LogH5 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 339536639082613610046721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH6)) = q11EdgeS003G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 5 0 q11EdgeS003G033082P05LogH6 q11EdgeS003G033082P05LogH5 q11EdgeS003G033082P05LogH6_exact hBridge32
theorem q11EdgeS003G033082P05LogH4_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 4 2 = q11EdgeS003G033082P05LogH4 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH4 = N3.frac (3744669555662556711478292) (33614127269178747394625379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3734903029908749710513931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (1 : Int) * (3734903029908749710513931 : Int) = (1085169528200777884929 : Int) * 339536639082613610046721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH5) = N3.frac (1085169528200777884929) (3734903029908749710513931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3734903029908749710513931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33614127269178747394625379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3734903029908749710513931 + (1085169528200777884929 : Int) * 9) * (33614127269178747394625379 : Int) = (3744669555662556711478292 : Int) * 9 * 3734903029908749710513931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH5)) = N3.frac (3744669555662556711478292) (33614127269178747394625379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33614127269178747394625379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33614127269178747394625379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3744669555662556711478292 : Int) * 33614127269178747394625379 = (3744669555662556711478292 : Int) * 33614127269178747394625379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH5)) = q11EdgeS003G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 4 1 q11EdgeS003G033082P05LogH5 q11EdgeS003G033082P05LogH4 q11EdgeS003G033082P05LogH5_exact hBridge32
theorem q11EdgeS003G033082P05LogH3_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 3 3 = q11EdgeS003G033082P05LogH3 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH3 = N3.frac (1271297000859676406162997342693131057998342729015) (8876954954522810231127248981352005432980819591757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH4 = N3.frac (3744669555662556711478292) (33614127269178747394625379) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33614127269178747394625379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1268136422074687175875321283050286490425831370251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (3744669555662556711478292 : Int) * (1268136422074687175875321283050286490425831370251 : Int) = (451511254998461469668008520406366796073051252 : Int) * 339536639082613610046721 * 33614127269178747394625379 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH4) = N3.frac (451511254998461469668008520406366796073051252) (1268136422074687175875321283050286490425831370251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1268136422074687175875321283050286490425831370251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8876954954522810231127248981352005432980819591757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1268136422074687175875321283050286490425831370251 + (451511254998461469668008520406366796073051252 : Int) * 7) * (8876954954522810231127248981352005432980819591757 : Int) = (1271297000859676406162997342693131057998342729015 : Int) * 7 * 1268136422074687175875321283050286490425831370251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH4)) = N3.frac (1271297000859676406162997342693131057998342729015) (8876954954522810231127248981352005432980819591757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8876954954522810231127248981352005432980819591757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8876954954522810231127248981352005432980819591757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1271297000859676406162997342693131057998342729015 : Int) * 8876954954522810231127248981352005432980819591757 = (1271297000859676406162997342693131057998342729015 : Int) * 8876954954522810231127248981352005432980819591757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH4)) = q11EdgeS003G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 3 2 q11EdgeS003G033082P05LogH4 q11EdgeS003G033082P05LogH3 q11EdgeS003G033082P05LogH4_exact hBridge32
theorem q11EdgeS003G033082P05LogH2_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 2 4 = q11EdgeS003G033082P05LogH2 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH2 = N3.frac (3020949314379559924541303808617991874280551167119174231473263272414053472) (15070257252732150648635073467065251125754276424332147488955344424582393985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH3 = N3.frac (1271297000859676406162997342693131057998342729015) (8876954954522810231127248981352005432980819591757) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8876954954522810231127248981352005432980819591757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3014051450546430129727014693413050225150855284866429497791068884916478797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (1271297000859676406162997342693131057998342729015 : Int) * (3014051450546430129727014693413050225150855284866429497791068884916478797 : Int) = (1379572766625958962857823040988329825939176450548946736438877499514935 : Int) * 339536639082613610046721 * 8876954954522810231127248981352005432980819591757 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH3) = N3.frac (1379572766625958962857823040988329825939176450548946736438877499514935) (3014051450546430129727014693413050225150855284866429497791068884916478797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3014051450546430129727014693413050225150855284866429497791068884916478797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15070257252732150648635073467065251125754276424332147488955344424582393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3014051450546430129727014693413050225150855284866429497791068884916478797 + (1379572766625958962857823040988329825939176450548946736438877499514935 : Int) * 5) * (15070257252732150648635073467065251125754276424332147488955344424582393985 : Int) = (3020949314379559924541303808617991874280551167119174231473263272414053472 : Int) * 5 * 3014051450546430129727014693413050225150855284866429497791068884916478797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH3)) = N3.frac (3020949314379559924541303808617991874280551167119174231473263272414053472) (15070257252732150648635073467065251125754276424332147488955344424582393985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15070257252732150648635073467065251125754276424332147488955344424582393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15070257252732150648635073467065251125754276424332147488955344424582393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3020949314379559924541303808617991874280551167119174231473263272414053472 : Int) * 15070257252732150648635073467065251125754276424332147488955344424582393985 = (3020949314379559924541303808617991874280551167119174231473263272414053472 : Int) * 15070257252732150648635073467065251125754276424332147488955344424582393985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH3)) = q11EdgeS003G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 2 3 q11EdgeS003G033082P05LogH3 q11EdgeS003G033082P05LogH2 q11EdgeS003G033082P05LogH3_exact hBridge32
theorem q11EdgeS003G033082P05LogH1_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 1 5 = q11EdgeS003G033082P05LogH1 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH1 = N3.frac (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649) (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH2 = N3.frac (3020949314379559924541303808617991874280551167119174231473263272414053472) (15070257252732150648635073467065251125754276424332147488955344424582393985) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15070257252732150648635073467065251125754276424332147488955344424582393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (3020949314379559924541303808617991874280551167119174231473263272414053472 : Int) * (5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185 : Int) = (3278242142203730469981042998061802393715193660655920957412154062221534690225872024043668923488 : Int) * 339536639082613610046721 * 15070257252732150648635073467065251125754276424332147488955344424582393985 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH2) = N3.frac (3278242142203730469981042998061802393715193660655920957412154062221534690225872024043668923488) (5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185 + (3278242142203730469981042998061802393715193660655920957412154062221534690225872024043668923488 : Int) * 3) * (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 : Int) = (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649 : Int) * 3 * 5116904497703056354460205599777896363113929125504555524250523358946353426780323371404049879373185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH2)) = N3.frac (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649) (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649 : Int) * 15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 = (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649 : Int) * 15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH2)) = q11EdgeS003G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 1 4 q11EdgeS003G033082P05LogH2 q11EdgeS003G033082P05LogH1 q11EdgeS003G033082P05LogH2_exact hBridge32
theorem q11EdgeS003G033082P05LogH0_exact : hsum (q11EdgeS003G033082P05LogY ^ 2) 0 6 = q11EdgeS003G033082P05LogH0 := by
  have hBridge1 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt2 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge6 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge8 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P05LogH0 = N3.frac (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692) (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P05LogH1 = N3.frac (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649) (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555) := rfl
  have hInt19 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085169528200777884929 : Int) * (5126739224129667545870148728772081770295074706486523287122759821133018030851000987476180886143649 : Int) * (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) = (1854460395019071133184041591997047514963342435035600711214141125195831300206139965502581857222361113871403603162055307 : Int) * 339536639082613610046721 * 15350713493109169063380616799333689089341787376513666572751570076839060280340970114212149638119555 := rfl
  have hBridge23 : ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH1) = N3.frac (1854460395019071133184041591997047514963342435035600711214141125195831300206139965502581857222361113871403603162055307) (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 + (1854460395019071133184041591997047514963342435035600711214141125195831300206139965502581857222361113871403603162055307 : Int) * 1) * (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) = (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692 : Int) * 1 * 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH1)) = N3.frac (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692) (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692 : Int) * 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 = (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692 : Int) * 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P05LogY ^ 2) * q11EdgeS003G033082P05LogH1)) = q11EdgeS003G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 0 5 q11EdgeS003G033082P05LogH1 q11EdgeS003G033082P05LogH0 q11EdgeS003G033082P05LogH1_exact hBridge32
theorem q11EdgeS003G033082P05LogP0_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P05LogP0 := by
  have hBridge1 : q11EdgeS003G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P05LogP1_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P05LogP1 := by
  have hBridge1 : q11EdgeS003G033082P05LogP1 = N3.frac (1085169528200777884929) (339536639082613610046721) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1085169528200777884929 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 1 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP0 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1085169528200777884929 : Int) * 339536639082613610046721 = (1085169528200777884929 : Int) * 339536639082613610046721 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP0 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 0 q11EdgeS003G033082P05LogP0 q11EdgeS003G033082P05LogP1 q11EdgeS003G033082P05LogP0_exact hBridge19
theorem q11EdgeS003G033082P05LogP2_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P05LogP2 := by
  have hBridge1 : q11EdgeS003G033082P05LogP2 = N3.frac (1177592904935498869282794246100562765335041) (115285129279517015988665571186389680947802851841) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP1 = N3.frac (1085169528200777884929) (339536639082613610046721) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115285129279517015988665571186389680947802851841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1085169528200777884929 : Int) * (1085169528200777884929 : Int) * (115285129279517015988665571186389680947802851841 : Int) = (1177592904935498869282794246100562765335041 : Int) * 339536639082613610046721 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP1 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1177592904935498869282794246100562765335041) (115285129279517015988665571186389680947802851841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115285129279517015988665571186389680947802851841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115285129279517015988665571186389680947802851841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1177592904935498869282794246100562765335041 : Int) * 115285129279517015988665571186389680947802851841 = (1177592904935498869282794246100562765335041 : Int) * 115285129279517015988665571186389680947802851841 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP1 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 1 q11EdgeS003G033082P05LogP1 q11EdgeS003G033082P05LogP2 q11EdgeS003G033082P05LogP1_exact hBridge19
theorem q11EdgeS003G033082P05LogP3_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P05LogP3 := by
  have hBridge1 : q11EdgeS003G033082P05LogP3 = N3.frac (1277887937061438791184489958706134012496163301691228892029497089) (39143525331771819866584606407961691235725393309953629841442453050863361) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP2 = N3.frac (1177592904935498869282794246100562765335041) (115285129279517015988665571186389680947802851841) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (115285129279517015988665571186389680947802851841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39143525331771819866584606407961691235725393309953629841442453050863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1177592904935498869282794246100562765335041 : Int) * (1085169528200777884929 : Int) * (39143525331771819866584606407961691235725393309953629841442453050863361 : Int) = (1277887937061438791184489958706134012496163301691228892029497089 : Int) * 115285129279517015988665571186389680947802851841 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP2 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1277887937061438791184489958706134012496163301691228892029497089) (39143525331771819866584606407961691235725393309953629841442453050863361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39143525331771819866584606407961691235725393309953629841442453050863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39143525331771819866584606407961691235725393309953629841442453050863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1277887937061438791184489958706134012496163301691228892029497089 : Int) * 39143525331771819866584606407961691235725393309953629841442453050863361 = (1277887937061438791184489958706134012496163301691228892029497089 : Int) * 39143525331771819866584606407961691235725393309953629841442453050863361 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP2 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 2 q11EdgeS003G033082P05LogP2 q11EdgeS003G033082P05LogP3 q11EdgeS003G033082P05LogP2_exact hBridge19
theorem q11EdgeS003G033082P05LogP4_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P05LogP4 := by
  have hBridge1 : q11EdgeS003G033082P05LogP4 = N3.frac (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681) (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP3 = N3.frac (1277887937061438791184489958706134012496163301691228892029497089) (39143525331771819866584606407961691235725393309953629841442453050863361) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (39143525331771819866584606407961691235725393309953629841442453050863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1277887937061438791184489958706134012496163301691228892029497089 : Int) * (1085169528200777884929 : Int) * (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 : Int) = (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681 : Int) * 39143525331771819866584606407961691235725393309953629841442453050863361 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP3 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681) (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681 : Int) * 13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 = (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681 : Int) * 13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP3 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 3 q11EdgeS003G033082P05LogP3 q11EdgeS003G033082P05LogP4 q11EdgeS003G033082P05LogP3_exact hBridge19
theorem q11EdgeS003G033082P05LogP5_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P05LogP5 := by
  have hBridge1 : q11EdgeS003G033082P05LogP5 = N3.frac (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649) (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP4 = N3.frac (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681) (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1386725049754426877210042281429491321583863768394600181944566583720002523808982471681 : Int) * (1085169528200777884929 : Int) * (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 : Int) = (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649 : Int) * 13290661032994951570026508051371159384711504222089754608442917815445073835793047717932597089281 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP4 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649) (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649 : Int) * 4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 = (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649 : Int) * 4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP4 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 4 q11EdgeS003G033082P05LogP4 q11EdgeS003G033082P05LogP5 q11EdgeS003G033082P05LogP4_exact hBridge19
theorem q11EdgeS003G033082P05LogP6_exact : (q11EdgeS003G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P05LogP6 := by
  have hBridge1 : q11EdgeS003G033082P05LogP6 = N3.frac (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921) (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321) := rfl
  have hBridge2 : q11EdgeS003G033082P05LogP5 = N3.frac (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649) (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601) := rfl
  have hBridge3 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hInt4 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge8 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge10 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge9.trans hBridge8
  have hInt11 : (4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504831767986211652720291658659706944467332700157038730903442784215436275923515582435253602043745819195649 : Int) * (1085169528200777884929 : Int) * (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 : Int) = (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921 : Int) * 4512666378329363447897568719766617557139297537527172946015651899387304004040302191260274223798414231209524583018297601 * 339536639082613610046721 := rfl
  have hBridge15 : (q11EdgeS003G033082P05LogP5 * (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921) (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921 : Int) * 1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 = (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921 : Int) * 1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 := rfl
  have hBridge19 : (q11EdgeS003G033082P05LogP5 * (q11EdgeS003G033082P05LogY ^ 2)) = q11EdgeS003G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05LogY ^ 2) 5 q11EdgeS003G033082P05LogP5 q11EdgeS003G033082P05LogP6 q11EdgeS003G033082P05LogP5_exact hBridge19
def q11EdgeS003G033082P05LogPositive : QI := ⟨((6926362871 : Rat) / 8589934592), ((443287223745 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P05LogPositive_exact : logPos q11EdgeS003G033082P05LogArgument q11EdgeS003G033082P05LogK = q11EdgeS003G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P05LogArgument q11EdgeS003G033082P05LogK q11EdgeS003G033082P05LogDown q11EdgeS003G033082P05LogUp q11EdgeS003G033082P05LogY q11EdgeS003G033082P05LogH0 q11EdgeS003G033082P05LogP6 q11EdgeS003G033082P05LogPositive
    q11EdgeS003G033082P05LogDown_exact q11EdgeS003G033082P05LogUp_exact q11EdgeS003G033082P05LogY_exact q11EdgeS003G033082P05LogH0_exact q11EdgeS003G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05LogDown = N3.frac (307819818367) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G033082P05LogUp = N3.frac (1231279273469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P05LogY = N3.frac (32941911423) (582697725311) := rfl
  have hBridge7 : q11EdgeS003G033082P05LogH0 = N3.frac (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692) (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385) := rfl
  have hBridge8 : q11EdgeS003G033082P05LogP6 = N3.frac (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921) (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (307819818367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307819818366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (582697725311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582697725310 rfl
  have hInt15 : (0 : Int) * 582697725311 ≤ (32941911423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32941911423 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32941911423 : Int) * (1739231016051823998573747998702144807013592894382997184927240122389307872855722483600708158019611840129538368065206631692 : Int) * (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) = (57293594074913477338602084906369573192761206283746887503131494811600259069889756113444098241555540334389289766684008749390048617716 : Int) * 582697725311 * 1737376555656804927440563957110147759498629551947961584216025981264112041555516343635205576162389479015666964462044576385 := rfl
  have hBridge21 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0) = N3.frac (57293594074913477338602084906369573192761206283746887503131494811600259069889756113444098241555540334389289766684008749390048617716) (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (57293594074913477338602084906369573192761206283746887503131494811600259069889756113444098241555540334389289766684008749390048617716 : Int) * (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) = (114587188149826954677204169812739146385522412567493775006262989623200518139779512226888196483111080668778579533368017498780097235432 : Int) * 1 * 1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) = N3.frac (114587188149826954677204169812739146385522412567493775006262989623200518139779512226888196483111080668778579533368017498780097235432) (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (892818530471118532040330800143710010525915454385042110967535917304216479860140814357897372067206512292107100879234423281612520370404058330827324649000831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32941911423 : Int) * (1632997579687139749240818044518604926011634824913503563563896802264798465397141410844813146705435247272587722294260854259473921 : Int) * (892818530471118532040330800143710010525915454385042110967535917304216479860140814357897372067206512292107100879234423281612520370404058330827324649000831 : Int) = (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 582697725311 * 1532215575399062160558842868675881441561688482753827454588218237727426527925625870897346864050536043490457065631588446428529497916147492216321 := rfl
  have hBridge31 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) = N3.frac (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583) (892818530471118532040330800143710010525915454385042110967535917304216479860140814357897372067206512292107100879234423281612520370404058330827324649000831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (582697725311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32941911423 : Int) * (32941911423 : Int) * (339536639082613610046721 : Int) = (1085169528200777884929 : Int) * 582697725311 * 582697725311 := rfl
  have hBridge36 : (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) = N3.frac (1085169528200777884929) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082P05LogY ^ 2) = (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogY) := pow_two q11EdgeS003G033082P05LogY
  have hBridge38 : (q11EdgeS003G033082P05LogY ^ 2) = N3.frac (1085169528200777884929) (339536639082613610046721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 339536639082613610046721 - (1085169528200777884929 : Int) * 1) * (339536639082613610046721 : Int) = (338451469554412832161792 : Int) * 1 * 339536639082613610046721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2)) = N3.frac (338451469554412832161792) (339536639082613610046721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (892818530471118532040330800143710010525915454385042110967535917304216479860140814357897372067206512292107100879234423281612520370404058330827324649000831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (339536639082613610046721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (889965055022642647164644707562147247548116225513350589899321402245156341416989000783376891268323242657494116174975020961980294956469871732572582693568512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (338451469554412832161792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 339536639082613610046721 * (889965055022642647164644707562147247548116225513350589899321402245156341416989000783376891268323242657494116174975020961980294956469871732572582693568512 : Int) = (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 892818530471118532040330800143710010525915454385042110967535917304216479860140814357897372067206512292107100879234423281612520370404058330827324649000831 * (338451469554412832161792 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))) = N3.frac (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583) (889965055022642647164644707562147247548116225513350589899321402245156341416989000783376891268323242657494116174975020961980294956469871732572582693568512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (889965055022642647164644707562147247548116225513350589899321402245156341416989000783376891268323242657494116174975020961980294956469871732572582693568512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * (444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 : Int) = (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 1 * 889965055022642647164644707562147247548116225513350589899321402245156341416989000783376891268323242657494116174975020961980294956469871732572582693568512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2)))) = N3.frac (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583) (444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G033082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G033082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1231279273469 : Int) * 274877906944 - (307819818367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1231279273468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (307819818367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1231279273468 : Int) = (1 : Int) * 1099511627776 * (307819818367 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) / q11EdgeS003G033082P05LogDown) = N3.frac (1) (1231279273468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((114587188149826954677204169812739146385522412567493775006262989623200518139779512226888196483111080668778579533368017498780097235432 : Int) * 444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 - (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735) * (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) = (19391101110708445498235207091404572033923054208645186101528043234750512658839634061900897776613542391947964147982024630297800049718444020468594475877167617 : Int) * 1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 * 444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) = N3.frac (19391101110708445498235207091404572033923054208645186101528043234750512658839634061900897776613542391947964147982024630297800049718444020468594475877167617) (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19391101110708445498235207091404572033923054208645186101528043234750512658839634061900897776613542391947964147982024630297800049718444020468594475877167617 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) * (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Int) = (13174045475266366428060485732982965734478108239051651657668971773033121930286231604103749364039583695737102514405985360912636837762553654026753899390357164358736128944177 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogK : Rat) * L2.lo)) = N3.frac (13174045475266366428060485732982965734478108239051651657668971773033121930286231604103749364039583695737102514405985360912636837762553654026753899390357164358736128944177) (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((114587188149826954677204169812739146385522412567493775006262989623200518139779512226888196483111080668778579533368017498780097235432 : Int) * 444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 + (53794061624027141671713459518591954148206743069722748027516738660919936838058962873455086277756352188315687083814863402271902164160499583 : Int) * 1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735) * (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) = (19391101110708486919662657592303659253286883524449880220720206921266493846728402970252263082014954952364398020373209633376854587163263769833260879461846527 : Int) * 1012365366989880220797673022959096064534954533741920324165890300514674790932643679560318102007687514172867507523561649455824087380735 * 444982527511321323582322353781073623774058112756675294949660701122578170708494500391688445634161621328747058087487510480990147478234935866286291346784256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) = N3.frac (19391101110708486919662657592303659253286883524449880220720206921266493846728402970252263082014954952364398020373209633376854587163263769833260879461846527) (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1231279273468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19391101110708486919662657592303659253286883524449880220720206921266493846728402970252263082014954952364398020373209633376854587163263769833260879461846527 : Int) * 1231279273468 + (1 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) * (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) = (19391101110847625356233043944664723722615228316222678146200798162755460800950295456496466024176000389403751934419929711308205986646546350698198579476008447 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 * 1231279273468 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) / q11EdgeS003G033082P05LogDown)) = N3.frac (19391101110847625356233043944664723722615228316222678146200798162755460800950295456496466024176000389403751934419929711308205986646546350698198579476008447) (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19391101110847625356233043944664723722615228316222678146200798162755460800950295456496466024176000389403751934419929711308205986646546350698198579476008447 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560) * (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Int) = (13174045475279639653670184517463252370665792127847810008596874691030126260984843890149563958621686316825758733698345409704710426543127024174915340275706560140112035141583 : Int) * 171318273091858709579194106205713345153012373411319988555619369932192595722770382650800051569152224211567617363682691535181206779120450308520222168511938560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) / q11EdgeS003G033082P05LogDown)) + ((q11EdgeS003G033082P05LogK : Rat) * L2.hi)) = N3.frac (13174045475279639653670184517463252370665792127847810008596874691030126260984843890149563958621686316825758733698345409704710426543127024174915340275706560140112035141583) (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (886574447488 : Int) * 16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 ≤ (13174045475266366428060485732982965734478108239051651657668971773033121930286231604103749364039583695737102514405985360912636837762553654026753899390357164358736128944177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745557396901613859234302838137287068390487733947163995993852084658890530366989236112386091954661667001076030204235795145311523267309298069931005969532341473081506660352 rfl
  have hInt114 : (13174045475266366428060485732982965734478108239051651657668971773033121930286231604103749364039583695737102514405985360912636837762553654026753899390357164358736128944177 : Int) * 1099511627776 < ((886574447488 : Int)+1) * 16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14592626300976146987780515945213976469303715968151681348131835508056620383746091995081161306531687840480271756096680069339590551462653080290838472686467658526918493339647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogK : Rat) * L2.lo))) = N3.frac (886574447488) 1099511627776 := root129_rdn_cert (886574447488 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((886574447490 : Int)-1) * 16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 < (13174045475279639653670184517463252370665792127847810008596874691030126260984843890149563958621686316825758733698345409704710426543127024174915340275706560140112035141583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1439594981853589188049592565843144290121516042696036854641630095981510800043405784002083332857042128540331946934097166686546740499081197274273392222389530038955409407 rfl
  have hInt118 : (13174045475279639653670184517463252370665792127847810008596874691030126260984843890149563958621686316825758733698345409704710426543127024174915340275706560140112035141583 : Int) * 1099511627776 ≤ (886574447490 : Int) * 16338183697877760847014818783351263537694203702098845344125687592715510914113081231193547398486349507481347786300915864484902074729962378360769478656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16336744102895907257826769190785420393404082186056149307271045962619529403313037825409545315153492465352807454353981767318215527989463297163495205263777610469961044590592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) / q11EdgeS003G033082P05LogDown)) + ((q11EdgeS003G033082P05LogK : Rat) * L2.hi))) = N3.frac (886574447490) 1099511627776 := root129_rup_cert (886574447490 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082P05LogPositive.lo = N3.frac (6926362871) (8589934592) := rfl
  have hBridge121 : q11EdgeS003G033082P05LogPositive.hi = N3.frac (443287223745) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (886574447488 : Int) * 8589934592 = (6926362871 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogK : Rat) * L2.lo))) = q11EdgeS003G033082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (886574447490 : Int) * 549755813888 = (443287223745 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P05LogY * q11EdgeS003G033082P05LogP6) / ((1 : Rat) - (q11EdgeS003G033082P05LogY ^ 2))))) + ((q11EdgeS003G033082P05LogUp - q11EdgeS003G033082P05LogDown) / q11EdgeS003G033082P05LogDown)) + ((q11EdgeS003G033082P05LogK : Rat) * L2.hi))) = q11EdgeS003G033082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082P05LogValue : QI := ⟨((6926362871 : Rat) / 8589934592), ((443287223745 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P05LogValue_exact : logI q11EdgeS003G033082P05LogArgument = q11EdgeS003G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P05LogArgument q11EdgeS003G033082P05LogK q11EdgeS003G033082P05LogPositive q11EdgeS003G033082P05LogValue q11EdgeS003G033082P05LogK_exact q11EdgeS003G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05LogArgument = N3.frac (952594276162904328345861394441155706210649) (425325312365340197050661978349604506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (425325312365340197050661978349604506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425325312365340197050661978349604506249999 rfl
  have hInt7 : (0 : Int) * 425325312365340197050661978349604506250000 < (952594276162904328345861394441155706210649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952594276162904328345861394441155706210648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P05LogPositive.lo = N3.frac (6926362871) (8589934592) := rfl
  have hBridge10 : q11EdgeS003G033082P05LogPositive.hi = N3.frac (443287223745) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082P05LogValue.lo = N3.frac (6926362871) (8589934592) := rfl
  have hBridge12 : q11EdgeS003G033082P05LogValue.hi = N3.frac (443287223745) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6926362871 : Int) * 8589934592 = (6926362871 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS003G033082P05LogPositive.lo = q11EdgeS003G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (443287223745 : Int) * 549755813888 = (443287223745 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082P05LogPositive.hi = q11EdgeS003G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P05AtanMagnitude : Rat := ((929270627672898157093 : Rat) / 298413097412500000000)
def q11EdgeS003G033082P05AtanReduced : Rat := ((298413097412500000000 : Rat) / 929270627672898157093)
def q11EdgeS003G033082P05AtanRatio : Rat := ((264381761977101842907 : Rat) / 4015495608104092628372)
def q11EdgeS003G033082P05AtanDown : Rat := ((72392264825 : Rat) / 1099511627776)
def q11EdgeS003G033082P05AtanUp : Rat := ((36196132413 : Rat) / 549755813888)
def q11EdgeS003G033082P05AtanIndex : Nat := 1
theorem q11EdgeS003G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P05AtanArgument = q11EdgeS003G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P05AtanArgument = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (298413097412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298413097412499999999 rfl
  have hInt5 : (0 : Int) * 298413097412500000000 ≤ (929270627672898157093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929270627672898157093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P05AtanMagnitude = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hInt8 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (929270627672898157093 : Int) * 298413097412500000000 = (929270627672898157093 : Int) * 298413097412500000000 := rfl
  have hBridge11 : q11EdgeS003G033082P05AtanArgument = q11EdgeS003G033082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P05AtanMagnitude = q11EdgeS003G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P05AtanMagnitude = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (298413097412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298413097412499999999 rfl
  have hInt5 : (1 : Int) * 298413097412500000000 < (929270627672898157093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630857530260398157092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (298413097412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 298413097412500000000 * (929270627672898157093 : Int) = (298413097412500000000 : Int) * 1 * (929270627672898157093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P05AtanMagnitude) = N3.frac (298413097412500000000) (929270627672898157093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P05AtanReduced = N3.frac (298413097412500000000) (929270627672898157093) := rfl
  have hInt14 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298413097412500000000 : Int) * 929270627672898157093 = (298413097412500000000 : Int) * 929270627672898157093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P05AtanMagnitude) = q11EdgeS003G033082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P05AtanIndex_exact : atIdx q11EdgeS003G033082P05AtanReduced = q11EdgeS003G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P05AtanReduced = N3.frac (298413097412500000000) (929270627672898157093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (929270627672898157093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929270627672898157092 rfl
  have hInt12 : (1 : Int) * 929270627672898157093 ≤ (298413097412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1458034151627101842907 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (929270627672898157093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929270627672898157092 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (298413097412500000000 : Int) * 8 < (3 : Int) * 929270627672898157093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400507103718694471278 rfl
  have hBridge25 : q11EdgeS003G033082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P05AtanIndex]
theorem q11EdgeS003G033082P05AtanRatio_exact : (q11EdgeS003G033082P05AtanReduced - (q11EdgeS003G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P05AtanReduced * ((q11EdgeS003G033082P05AtanIndex : Rat) / 4)) = q11EdgeS003G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P05AtanReduced = N3.frac (298413097412500000000) (929270627672898157093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3717082510691592628372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((298413097412500000000 : Int) * 4 - (1 : Int) * 929270627672898157093) * (3717082510691592628372 : Int) = (264381761977101842907 : Int) * 929270627672898157093 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P05AtanReduced - ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (264381761977101842907) (3717082510691592628372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298413097412500000000 : Int) * (1 : Int) * (929270627672898157093 : Int) = (74603274353125000000 : Int) * 929270627672898157093 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P05AtanReduced * ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (74603274353125000000) (929270627672898157093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 929270627672898157093 + (74603274353125000000 : Int) * 1) * (929270627672898157093 : Int) = (1003873902026023157093 : Int) * 1 * 929270627672898157093 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P05AtanReduced * ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1003873902026023157093) (929270627672898157093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3717082510691592628372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (929270627672898157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4015495608104092628372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1003873902026023157093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (264381761977101842907 : Int) * 929270627672898157093 * (4015495608104092628372 : Int) = (264381761977101842907 : Int) * 3717082510691592628372 * (1003873902026023157093 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P05AtanReduced - ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P05AtanReduced * ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (264381761977101842907) (4015495608104092628372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P05AtanRatio = N3.frac (264381761977101842907) (4015495608104092628372) := rfl
  have hInt35 : (4015495608104092628372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4015495608104092628372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (264381761977101842907 : Int) * 4015495608104092628372 = (264381761977101842907 : Int) * 4015495608104092628372 := rfl
  have hBridge38 : ((q11EdgeS003G033082P05AtanReduced - ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P05AtanReduced * ((q11EdgeS003G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P05AtanDown_exact : rdn q11EdgeS003G033082P05AtanRatio = q11EdgeS003G033082P05AtanDown := by
  have hBridge1 : q11EdgeS003G033082P05AtanRatio = N3.frac (264381761977101842907) (4015495608104092628372) := rfl
  have hInt2 : 0 < (4015495608104092628372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72392264825 : Int) * 4015495608104092628372 ≤ (264381761977101842907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234341614168877169932 rfl
  have hInt4 : (264381761977101842907 : Int) * 1099511627776 < ((72392264825 : Int)+1) * 4015495608104092628372 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3781153993935215458439 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P05AtanRatio) = N3.frac (72392264825) 1099511627776 := root129_rdn_cert (72392264825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72392264825 : Int) * 1099511627776 = (72392264825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P05AtanRatio) = q11EdgeS003G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P05AtanUp_exact : rup q11EdgeS003G033082P05AtanRatio = q11EdgeS003G033082P05AtanUp := by
  have hBridge1 : q11EdgeS003G033082P05AtanRatio = N3.frac (264381761977101842907) (4015495608104092628372) := rfl
  have hInt2 : 0 < (4015495608104092628372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72392264826 : Int)-1) * 4015495608104092628372 < (264381761977101842907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234341614168877169931 rfl
  have hInt4 : (264381761977101842907 : Int) * 1099511627776 ≤ (72392264826 : Int) * 4015495608104092628372 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3781153993935215458440 rfl
  have hBridge5 : (rup q11EdgeS003G033082P05AtanRatio) = N3.frac (72392264826) 1099511627776 := root129_rup_cert (72392264826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P05AtanUp = N3.frac (36196132413) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72392264826 : Int) * 549755813888 = (36196132413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P05AtanRatio) = q11EdgeS003G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P05AtanH0 : Rat := ((1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G033082P05AtanH1 : Rat := ((492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G033082P05AtanH2 : Rat := ((1220646447487580058477174537154684965592094114491521463616020586818209407893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G033082P05AtanH3 : Rat := ((144202555380976170473142917609786313488957243083999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082P05AtanH4 : Rat := ((13251018255702484531242311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P05AtanP1 : Rat := ((5240640006492932280625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P05AtanP2 : Rat := ((27464307677654241296427369600782163750390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P05AtanP3 : Rat := ((143930549566145812992967380515659256203523455263646004015869140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P05AtanP4 : Rat := ((754288196212857704849589310873306975488204803499808522031389662632425127929840087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P05AtanP5 : Rat := ((3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P05AtanP6 : Rat := ((20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P05AtanH6_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 6 0 = q11EdgeS003G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P05AtanH5_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 5 1 = q11EdgeS003G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5240640006492932280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH6)) = q11EdgeS003G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 5 0 q11EdgeS003G033082P05AtanH6 q11EdgeS003G033082P05AtanH5 q11EdgeS003G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a32e0c508162e195 : q11EdgeS003G033082P05AtanH4 = N3.frac (13251018255702484531242311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanH4_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 4 2 = q11EdgeS003G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH4 = N3.frac (13251018255702484531242311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32e0c508162e195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5240640006492932280625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5240640006492932280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH5) = N3.frac (-5240640006492932280625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5240640006492932280625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251018255702484531242311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH5)) = N3.frac (13251018255702484531242311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251018255702484531242311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251018255702484531242311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH5)) = q11EdgeS003G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 4 1 q11EdgeS003G033082P05AtanH5 q11EdgeS003G033082P05AtanH4 q11EdgeS003G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f33cb74a259b9d4 : q11EdgeS003G033082P05AtanH3 = N3.frac (144202555380976170473142917609786313488957243083999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanH3_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 3 3 = q11EdgeS003G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH3 = N3.frac (144202555380976170473142917609786313488957243083999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f33cb74a259b9d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH4 = N3.frac (13251018255702484531242311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32e0c508162e195
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5240640006492932280625 : Int) * (13251018255702484531242311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-69443816397602632717411547017957922425725524375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH4) = N3.frac (-69443816397602632717411547017957922425725524375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-69443816397602632717411547017957922425725524375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144202555380976170473142917609786313488957243083999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH4)) = N3.frac (144202555380976170473142917609786313488957243083999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144202555380976170473142917609786313488957243083999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144202555380976170473142917609786313488957243083999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH4)) = q11EdgeS003G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 3 2 q11EdgeS003G033082P05AtanH4 q11EdgeS003G033082P05AtanH3 q11EdgeS003G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af0fdda0d755caa8 : q11EdgeS003G033082P05AtanH2 = N3.frac (1220646447487580058477174537154684965592094114491521463616020586818209407893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanH2_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 2 4 = q11EdgeS003G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH2 = N3.frac (1220646447487580058477174537154684965592094114491521463616020586818209407893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af0fdda0d755caa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH3 = N3.frac (144202555380976170473142917609786313488957243083999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f33cb74a259b9d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5240640006492932280625 : Int) * (144202555380976170473142917609786313488957243083999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-755713680768056384810126172031513175270445208656494872450502135515219375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH3) = N3.frac (-755713680768056384810126172031513175270445208656494872450502135515219375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-755713680768056384810126172031513175270445208656494872450502135515219375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220646447487580058477174537154684965592094114491521463616020586818209407893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH3)) = N3.frac (1220646447487580058477174537154684965592094114491521463616020586818209407893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220646447487580058477174537154684965592094114491521463616020586818209407893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220646447487580058477174537154684965592094114491521463616020586818209407893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH3)) = q11EdgeS003G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 2 3 q11EdgeS003G033082P05AtanH3 q11EdgeS003G033082P05AtanH2 q11EdgeS003G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0bacaa9f5e3e9311 : q11EdgeS003G033082P05AtanH1 = N3.frac (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanH1_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 1 5 = q11EdgeS003G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH1 = N3.frac (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bacaa9f5e3e9311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH2 = N3.frac (1220646447487580058477174537154684965592094114491521463616020586818209407893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af0fdda0d755caa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5240640006492932280625 : Int) * (1220646447487580058477174537154684965592094114491521463616020586818209407893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1279393721297377255956031491368959990022899910442824467071947289417097491887375748613905473194625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH2) = N3.frac (-1279393721297377255956031491368959990022899910442824467071947289417097491887375748613905473194625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1279393721297377255956031491368959990022899910442824467071947289417097491887375748613905473194625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH2)) = N3.frac (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH2)) = q11EdgeS003G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 1 4 q11EdgeS003G033082P05AtanH2 q11EdgeS003G033082P05AtanH1 q11EdgeS003G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a16daa536e3d870 : q11EdgeS003G033082P05AtanH0 = N3.frac (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanH0_exact : hsum (-q11EdgeS003G033082P05AtanDown ^ 2) 0 6 = q11EdgeS003G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge8 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (-5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P05AtanH0 = N3.frac (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a16daa536e3d870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P05AtanH1 = N3.frac (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bacaa9f5e3e9311
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5240640006492932280625 : Int) * (492133611576432851777293982633797578483201844753943965390694664117515659163440591306690336609154431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2579095093367307273323343994942502944955759371156847084895522667728476438679852602286722143782046513376166008925654199375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH1) = N3.frac (-2579095093367307273323343994942502944955759371156847084895522667728476438679852602286722143782046513376166008925654199375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2579095093367307273323343994942502944955759371156847084895522667728476438679852602286722143782046513376166008925654199375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH1)) = N3.frac (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P05AtanDown ^ 2)) * q11EdgeS003G033082P05AtanH1)) = q11EdgeS003G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P05AtanDown ^ 2) 0 5 q11EdgeS003G033082P05AtanH1 q11EdgeS003G033082P05AtanH0 q11EdgeS003G033082P05AtanH1_exact hBridge33
theorem q11EdgeS003G033082P05AtanP0_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bbfa9379c63b51f5 : q11EdgeS003G033082P05AtanP1 = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP1_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP1 = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbfa9379c63b51f5
  have hBridge2 : q11EdgeS003G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP0 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5240640006492932280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5240640006492932280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP0 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 0 q11EdgeS003G033082P05AtanP0 q11EdgeS003G033082P05AtanP1 q11EdgeS003G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_86cb316fd64f9c79 : q11EdgeS003G033082P05AtanP2 = N3.frac (27464307677654241296427369600782163750390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP2_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP2 = N3.frac (27464307677654241296427369600782163750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86cb316fd64f9c79
  have hBridge2 : q11EdgeS003G033082P05AtanP1 = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbfa9379c63b51f5
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5240640006492932280625 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27464307677654241296427369600782163750390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP1 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (27464307677654241296427369600782163750390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27464307677654241296427369600782163750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27464307677654241296427369600782163750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP1 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 1 q11EdgeS003G033082P05AtanP1 q11EdgeS003G033082P05AtanP2 q11EdgeS003G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_290c5b63a4279730 : q11EdgeS003G033082P05AtanP3 = N3.frac (143930549566145812992967380515659256203523455263646004015869140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP3_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP3 = N3.frac (143930549566145812992967380515659256203523455263646004015869140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_290c5b63a4279730
  have hBridge2 : q11EdgeS003G033082P05AtanP2 = N3.frac (27464307677654241296427369600782163750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86cb316fd64f9c79
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27464307677654241296427369600782163750390625 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (143930549566145812992967380515659256203523455263646004015869140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP2 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (143930549566145812992967380515659256203523455263646004015869140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143930549566145812992967380515659256203523455263646004015869140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (143930549566145812992967380515659256203523455263646004015869140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP2 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 2 q11EdgeS003G033082P05AtanP2 q11EdgeS003G033082P05AtanP3 q11EdgeS003G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_297efd90f450b126 : q11EdgeS003G033082P05AtanP4 = N3.frac (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP4_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP4 = N3.frac (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_297efd90f450b126
  have hBridge2 : q11EdgeS003G033082P05AtanP3 = N3.frac (143930549566145812992967380515659256203523455263646004015869140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_290c5b63a4279730
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143930549566145812992967380515659256203523455263646004015869140625 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP3 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP3 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 3 q11EdgeS003G033082P05AtanP3 q11EdgeS003G033082P05AtanP4 q11EdgeS003G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ea39bdf8ef4b49 : q11EdgeS003G033082P05AtanP5 = N3.frac (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP5_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP5 = N3.frac (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ea39bdf8ef4b49
  have hBridge2 : q11EdgeS003G033082P05AtanP4 = N3.frac (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_297efd90f450b126
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (754288196212857704849589310873306975488204803499808522031389662632425127929840087890625 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP4 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP4 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 4 q11EdgeS003G033082P05AtanP4 q11EdgeS003G033082P05AtanP5 q11EdgeS003G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62e1e03e116447d6 : q11EdgeS003G033082P05AtanP6 = N3.frac (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanP6_exact : (q11EdgeS003G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P05AtanP6 = N3.frac (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62e1e03e116447d6
  have hBridge2 : q11EdgeS003G033082P05AtanP5 = N3.frac (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ea39bdf8ef4b49
  have hBridge3 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72392264825 : Int) * (72392264825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5240640006492932280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P05AtanDown ^ 2) = (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanDown) := pow_two q11EdgeS003G033082P05AtanDown
  have hBridge10 : (q11EdgeS003G033082P05AtanDown ^ 2) = N3.frac (5240640006492932280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3952952897498492780427819391632734514865748792205587120473673650282073862468238585167178986859226226806640625 : Int) * (5240640006492932280625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P05AtanP5 * (q11EdgeS003G033082P05AtanDown ^ 2)) = N3.frac (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P05AtanP5 * (q11EdgeS003G033082P05AtanDown ^ 2)) = q11EdgeS003G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P05AtanDown ^ 2) 5 q11EdgeS003G033082P05AtanP5 q11EdgeS003G033082P05AtanP6 q11EdgeS003G033082P05AtanP5_exact hBridge19
def q11EdgeS003G033082P05AtanSeries : QI := ⟨((2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675 : Rat) / (9009 * 2 ^ 520)), ((2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G033082P05AtanShifted : QI := ⟨((4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082P05AtanPositive : QI := ⟨((18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082P05AtanValue : QI := ⟨((692732003603 : Rat) / 549755813888), ((173183000901 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e1fd5be0c300c13d : q11EdgeS003G033082P05AtanSeries.lo = N3.frac (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79b069632aa70042 : q11EdgeS003G033082P05AtanSeries.hi = N3.frac (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanSeries_exact : atser q11EdgeS003G033082P05AtanRatio = q11EdgeS003G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P05AtanRatio q11EdgeS003G033082P05AtanDown q11EdgeS003G033082P05AtanUp q11EdgeS003G033082P05AtanH0 q11EdgeS003G033082P05AtanP6 q11EdgeS003G033082P05AtanSeries
    q11EdgeS003G033082P05AtanDown_exact q11EdgeS003G033082P05AtanUp_exact q11EdgeS003G033082P05AtanH0_exact q11EdgeS003G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05AtanDown = N3.frac (72392264825) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P05AtanUp = N3.frac (36196132413) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P05AtanH0 = N3.frac (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a16daa536e3d870
  have hBridge7 : q11EdgeS003G033082P05AtanP6 = N3.frac (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62e1e03e116447d6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72392264825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72392264825 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (72392264825 : Int) * (1786920070420860345358228642203144725965530355059495047306751411414940325618991095276057507679353470671704732168188358710193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (129359190959014571325513847359270224449898727285043244095406251185592888013781735418541161577853227633648919605325188104230387082861225 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) = N3.frac (129359190959014571325513847359270224449898727285043244095406251185592888013781735418541161577853227633648919605325188104230387082861225) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72392264825 : Int) * (20716003098412756676779338002889472533695568706396707358112915084618504051003504377361127834110090089297405775642454624176025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) = N3.frac (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat)) = N3.frac (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((129359190959014571325513847359270224449898727285043244095406251185592888013781735418541161577853227633648919605325188104230387082861225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) - ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat))) = N3.frac (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((129359190959014571325513847359270224449898727285043244095406251185592888013781735418541161577853227633648919605325188104230387082861225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1499678382415816818503696764793361310863853345722453110576536261058440029355580995888973500827576309949025697095793109666396677494049072265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2033013657412557284358689428063153442050790642950865881818153477293893521332317764480747058765821022097830411768084604173503317901882647457704485767068939610925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) + ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat))) = N3.frac (2033013657412557284358689428063153442050790642950865881818153477293893521332317764480747058765821022097830411768084604173503317901882647457704485767068939610925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36196132413 : Int) * 1099511627776 - (72392264825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082P05AtanUp - q11EdgeS003G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2033013657412557284358689428063153442050790642950865881818153477293893521332317764480747058765821022097830411768084604173503317901882647457704485767068939610925 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) + ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P05AtanUp - q11EdgeS003G033082P05AtanDown)) = N3.frac (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082P05AtanSeries.lo = N3.frac (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1fd5be0c300c13d
  have hBridge52 : q11EdgeS003G033082P05AtanSeries.hi = N3.frac (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79b069632aa70042
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) - ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat))) = q11EdgeS003G033082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanH0) + ((q11EdgeS003G033082P05AtanDown * q11EdgeS003G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P05AtanUp - q11EdgeS003G033082P05AtanDown)) = q11EdgeS003G033082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce8e4e09e893e7d2 : q11EdgeS003G033082P05AtanShifted.lo = N3.frac (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b4fe66983b95231 : q11EdgeS003G033082P05AtanShifted.hi = N3.frac (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanShifted_exact : atanS q11EdgeS003G033082P05AtanReduced = q11EdgeS003G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P05AtanReduced q11EdgeS003G033082P05AtanRatio q11EdgeS003G033082P05AtanIndex q11EdgeS003G033082P05AtanSeries q11EdgeS003G033082P05AtanShifted
    q11EdgeS003G033082P05AtanIndex_exact q11EdgeS003G033082P05AtanRatio_exact q11EdgeS003G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P05AtanSeries.lo = N3.frac (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1fd5be0c300c13d
  have hBridge9 : q11EdgeS003G033082P05AtanSeries.hi = N3.frac (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79b069632aa70042
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2033013657412555205804451399741042995927074639352089024517416305973882262253059937482866371930560719980558264747319014823887143132632649831909479015054779454675 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P05AtanSeries.lo) = N3.frac (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2033013657440681117048486202075670251493997278199355002485422202391983666381582738475774327237484859780329410936263484995976070167547738270599193929393307806509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P05AtanSeries.hi) = N3.frac (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P05AtanShifted.lo = N3.frac (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8e4e09e893e7d2
  have hBridge21 : q11EdgeS003G033082P05AtanShifted.hi = N3.frac (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b4fe66983b95231
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P05AtanSeries.lo) = q11EdgeS003G033082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P05AtanSeries.hi) = q11EdgeS003G033082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d6400233fa7a84f0 : q11EdgeS003G033082P05AtanPositive.lo = N3.frac (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7387ad52b280c469 : q11EdgeS003G033082P05AtanPositive.hi = N3.frac (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P05AtanPositive_exact : atanP q11EdgeS003G033082P05AtanMagnitude = q11EdgeS003G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P05AtanMagnitude q11EdgeS003G033082P05AtanReduced q11EdgeS003G033082P05AtanShifted q11EdgeS003G033082P05AtanPositive
    q11EdgeS003G033082P05AtanReduced_exact q11EdgeS003G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05AtanMagnitude = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (298413097412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298413097412499999999 rfl
  have hInt7 : (1 : Int) * 298413097412500000000 < (929270627672898157093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630857530260398157092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P05AtanShifted.lo = N3.frac (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8e4e09e893e7d2
  have hBridge24 : q11EdgeS003G033082P05AtanShifted.hi = N3.frac (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b4fe66983b95231
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4581623901414655811812519186198658512073462492440880339130621727725358969854919300786602593246791478485797493234938760981378182703676404852238600033942390700603689080096598033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P05AtanShifted.hi) = N3.frac (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4581623901401244332193550334892342175208421435261338632348096551182555948156083201974160522359152612455417584677207364183301844172067375326125973527028263543420290155805628399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P05AtanShifted.lo) = N3.frac (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P05AtanPositive.lo = N3.frac (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6400233fa7a84f0
  have hBridge46 : q11EdgeS003G033082P05AtanPositive.hi = N3.frac (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7387ad52b280c469
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P05AtanShifted.hi) = q11EdgeS003G033082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P05AtanShifted.lo) = q11EdgeS003G033082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P05AtanValue_exact : atanI q11EdgeS003G033082P05AtanArgument = q11EdgeS003G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P05AtanArgument q11EdgeS003G033082P05AtanMagnitude q11EdgeS003G033082P05AtanPositive q11EdgeS003G033082P05AtanValue
    q11EdgeS003G033082P05AtanMagnitude_exact q11EdgeS003G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05AtanArgument = N3.frac (929270627672898157093) (298413097412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (298413097412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298413097412499999999 rfl
  have hInt7 : (0 : Int) * 298413097412500000000 ≤ (929270627672898157093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929270627672898157093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P05AtanPositive.lo = N3.frac (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6400233fa7a84f0
  have hBridge10 : q11EdgeS003G033082P05AtanPositive.hi = N3.frac (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7387ad52b280c469
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1385464007206 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14629585278352991123574862997012188960490825774645424701312723705507151712854559184708536959483064478076433042196186617573202425377524095713668717368447401672957197164899991552 rfl
  have hInt13 : (18579749077045841118160449441666739944855970321491046218757160598947258184329782351822003354453095873000879332762914333428851032756055690554865171944672553442881230652049414127 : Int) * 1099511627776 < ((1385464007206 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115402714915179929899549992347731420669038321755560642914762262081882973050297347763153171398970797809736026456407722287816706733416657295049635157896790327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P05AtanPositive.lo) = N3.frac (1385464007206) 1099511627776 := root129_rdn_cert (1385464007206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1385464007208 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14630675152883338766628541969995401019366776321494198526928294158946258784167554064147906062315309010407450000905936609906436464272289748616723525883624998813317128443444330495 rfl
  have hInt17 : (18579749077059252597853143232939397136988383443617387527445485095972066132749755880472390598770259021693617691975055906606358216630927691780282894112141384365108221338972104721 : Int) * 1099511627776 ≤ (1385464007208 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114312840384832286845871019364519361793087774906786817299191808642775901737302468323784068566726265478719067746657729954582667838651004391994826642719193186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G033082P05AtanPositive.hi) = N3.frac (1385464007208) 1099511627776 := root129_rup_cert (1385464007208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P05AtanValue.lo = N3.frac (692732003603) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G033082P05AtanValue.hi = N3.frac (173183000901) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1385464007206 : Int) * 549755813888 = (692732003603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P05AtanPositive.lo) = q11EdgeS003G033082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1385464007208 : Int) * 137438953472 = (173183000901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P05AtanPositive.hi) = q11EdgeS003G033082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P05 : EV := ⟨⟨((-301101782701 : Rat) / 1099511627776), ((-150550891349 : Rat) / 549755813888)⟩, ⟨((6926362871 : Rat) / 17179869184), ((443287223745 : Rat) / 1099511627776)⟩, ⟨((692732003603 : Rat) / 549755813888), ((173183000901 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G033082P05AtU_exact : edge q11EdgeS003G033082P05U q11EdgeS003G033082Y = q11EdgeS003G033082P05 := by
  refine q11Edge082_exact q11EdgeS003G033082P05U q11EdgeS003G033082Y q11EdgeS003G033082P05LogArgument q11EdgeS003G033082P05AtanArgument q11EdgeS003G033082P05LogValue q11EdgeS003G033082P05AtanValue q11EdgeS003G033082P05
    q11EdgeS003G033082P05LogArgument_exact q11EdgeS003G033082P05AtanArgument_exact q11EdgeS003G033082P05LogValue_exact q11EdgeS003G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P05U = N3.frac (929270627672898157093) (652169695988199222500) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (652169695988199222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652169695988199222499 rfl
  have hInt18 : (0 : Int) * 652169695988199222500 ≤ (929270627672898157093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929270627672898157093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P05LogValue.lo = N3.frac (6926362871) (8589934592) := rfl
  have hBridge25 : q11EdgeS003G033082P05LogValue.hi = N3.frac (443287223745) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (6926362871 : Int) * (17179869184 : Int) = (6926362871 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) = N3.frac (6926362871) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (443287223745 : Int) * (1099511627776 : Int) = (443287223745 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) = N3.frac (443287223745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P05AtanValue.lo = N3.frac (692732003603) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G033082P05AtanValue.hi = N3.frac (173183000901) (137438953472) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((6926362871 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-10253506313 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-10253506313) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11204190062846312250280509440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (929270627672898157093 : Int) * (-10253506313 : Int) * (11204190062846312250280509440000 : Int) = (-9528282247329533752759141228109 : Int) * 652169695988199222500 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (-9528282247329533752759141228109) (11204190062846312250280509440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (692732003603 : Int) * (2240838012569262450056101888 : Int) = (1292001892949614624857734375 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.lo) = N3.frac (1292001892949614624857734375) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11204190062846312250280509440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11204190062846312250280509440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9528282247329533752759141228109 : Int) * 2240838012569262450056101888 + (1292001892949614624857734375 : Int) * 11204190062846312250280509440000) * (11204190062846312250280509440000 : Int) = (-3068272782581460628470469353109 : Int) * 11204190062846312250280509440000 * 2240838012569262450056101888 := rfl
  have hBridge57 : ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.lo)) = N3.frac (-3068272782581460628470469353109) (11204190062846312250280509440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((443287223745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-656224404031 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-656224404031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (929270627672898157093 : Int) * (-656224404031 : Int) * (717068164022163984017952604160000 : Int) = (-609810063828160889548912140441883 : Int) * 652169695988199222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (-609810063828160889548912140441883) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (560209503142315612514025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (173183000901 : Int) * (560209503142315612514025472 : Int) = (323000473237869926679140625 : Int) * 260867878395279689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.hi) = N3.frac (323000473237869926679140625) (560209503142315612514025472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (560209503142315612514025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-609810063828160889548912140441883 : Int) * 560209503142315612514025472 + (323000473237869926679140625 : Int) * 717068164022163984017952604160000) * (717068164022163984017952604160000 : Int) = (-196369458083687383399612140441883 : Int) * 717068164022163984017952604160000 * 560209503142315612514025472 := rfl
  have hBridge77 : ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.hi)) = N3.frac (-196369458083687383399612140441883) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11204190062846312250280509440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-301101782701 : Int) * 11204190062846312250280509440000 ≤ (-3068272782581460628470469353109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6915129813934552114860881084416 rfl
  have hInt80 : (-3068272782581460628470469353109 : Int) * 1099511627776 < ((-301101782701 : Int)+1) * 11204190062846312250280509440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4289060248911760135419628355583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.lo))) = N3.frac (-301101782701) 1099511627776 := root129_rdn_cert (-301101782701 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (717068164022163984017952604160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-301101782698 : Int)-1) * 717068164022163984017952604160000 < (-196369458083687383399612140441883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686393181495928708359186171297791 rfl
  have hInt84 : (-196369458083687383399612140441883 : Int) * 1099511627776 ≤ (-301101782698 : Int) * 717068164022163984017952604160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30674982526235275658766432862208 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.hi))) = N3.frac (-301101782698) 1099511627776 := root129_rup_cert (-301101782698 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P05.g.lo = N3.frac (-301101782701) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-301101782701 : Int) * 1099511627776 = (-301101782701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.lo))) = q11EdgeS003G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P05.g.hi = N3.frac (-150550891349) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-301101782698 : Int) * 549755813888 = (-150550891349 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P05AtanValue.hi))) = q11EdgeS003G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P05.l.lo = N3.frac (6926362871) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6926362871 : Int) * 17179869184 = (6926362871 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.lo) = q11EdgeS003G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P05.l.hi = N3.frac (443287223745) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (443287223745 : Int) * 1099511627776 = (443287223745 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P05LogValue.hi) = q11EdgeS003G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P05.a.lo = N3.frac (692732003603) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (692732003603 : Int) * 549755813888 = (692732003603 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G033082P05AtanValue.lo = q11EdgeS003G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P05.a.hi = N3.frac (173183000901) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (173183000901 : Int) * 137438953472 = (173183000901 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G033082P05AtanValue.hi = q11EdgeS003G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P05_exact : edge (q11EdgeS003G033082X - pinnedEdge 5) q11EdgeS003G033082Y = q11EdgeS003G033082P05 := by
  rw [q11EdgeS003G033082P05U_exact]
  exact q11EdgeS003G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
