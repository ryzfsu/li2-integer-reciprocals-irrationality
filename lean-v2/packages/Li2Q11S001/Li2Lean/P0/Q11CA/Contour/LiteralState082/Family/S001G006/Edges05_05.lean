/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P05U : Rat := ((3825237107598804727693 : Rat) / 2503182688647283722500)
def q11EdgeS001G006082P05LogArgument : Rat := ((14674164773188921000700780310209487881102249 : Rat) / 6265923572743444161191368377413457006250000)
def q11EdgeS001G006082P05AtanArgument : Rat := ((3825237107598804727693 : Rat) / 204269047675000000000)
theorem q11EdgeS001G006082P05U_exact : q11EdgeS001G006082X - pinnedEdge 5 = q11EdgeS001G006082P05U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (28 : Int) * 5006365377294567445000) * (2503182688647283722500 : Int) = (3825237107598804727693 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 5) = N3.frac (3825237107598804727693) (2503182688647283722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P05U = N3.frac (3825237107598804727693) (2503182688647283722500) := rfl
  have hInt9 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3825237107598804727693 : Int) * 2503182688647283722500 = (3825237107598804727693 : Int) * 2503182688647283722500 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 5) = q11EdgeS001G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P05LogArgument_exact : q11EdgeS001G006082P05U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P05LogArgument := by
  have hBridge1 : q11EdgeS001G006082P05U = N3.frac (3825237107598804727693) (2503182688647283722500) := rfl
  have hInt2 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3825237107598804727693 : Int) * (3825237107598804727693 : Int) * (6265923572743444161191368377413457006250000 : Int) = (14632438929350869577795155310209487881102249 : Int) * 2503182688647283722500 * 2503182688647283722500 := rfl
  have hBridge6 : (q11EdgeS001G006082P05U * q11EdgeS001G006082P05U) = N3.frac (14632438929350869577795155310209487881102249) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05U ^ 2) = (q11EdgeS001G006082P05U * q11EdgeS001G006082P05U) := pow_two q11EdgeS001G006082P05U
  have hBridge8 : (q11EdgeS001G006082P05U ^ 2) = N3.frac (14632438929350869577795155310209487881102249) (6265923572743444161191368377413457006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14632438929350869577795155310209487881102249 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 6265923572743444161191368377413457006250000) * (6265923572743444161191368377413457006250000 : Int) = (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P05U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P05LogArgument = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := rfl
  have hInt23 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 = (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P05U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P05AtanArgument_exact : q11EdgeS001G006082P05U / q11EdgeS001G006082Y = q11EdgeS001G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P05U = N3.frac (3825237107598804727693) (2503182688647283722500) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3825237107598804727693 : Int) * 1001273075458913489 * (204269047675000000000 : Int) = (3825237107598804727693 : Int) * 2503182688647283722500 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P05U / q11EdgeS001G006082Y) = N3.frac (3825237107598804727693) (204269047675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P05AtanArgument = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hInt10 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3825237107598804727693 : Int) * 204269047675000000000 = (3825237107598804727693 : Int) * 204269047675000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P05U / q11EdgeS001G006082Y) = q11EdgeS001G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P05LogK : Int := 1
def q11EdgeS001G006082P05LogDown : Rat := ((1287472996495 : Rat) / 1099511627776)
def q11EdgeS001G006082P05LogUp : Rat := ((80467062281 : Rat) / 68719476736)
def q11EdgeS001G006082P05LogY : Rat := ((187961368719 : Rat) / 2386984624271)
theorem q11EdgeS001G006082P05LogK_exact : logRed q11EdgeS001G006082P05LogArgument = q11EdgeS001G006082P05LogK := by
  have hBridge1 : q11EdgeS001G006082P05LogArgument = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := rfl
  have hInt2 : (6265923572743444161191368377413457006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2932877054675355262074698533429323245539751 : Int) * 14674164773188921000700780310209487881102249 + (6868504005861631982066728416143135926871492 : Int) * 6265923572743444161191368377413457006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P05LogArgument.num = (14674164773188921000700780310209487881102249 : Int) ∧ q11EdgeS001G006082P05LogArgument.den = (6265923572743444161191368377413457006250000 : Nat) := N3.canonical hInt2 (-2932877054675355262074698533429323245539751) (6868504005861631982066728416143135926871492) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14674164773188921000700780310209487881102249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14674164773188921000700780310209487881102249 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14674164773188921000700780310209487881102249 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6265923572743444161191368377413457006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6265923572743444161191368377413457006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6265923572743444161191368377413457006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12531847145486888322382736754826914012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14674164773188921000700780310209487881102249 : Int) * 1 * (12531847145486888322382736754826914012500000 : Int) = (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (14674164773188921000700780310209487881102249) (12531847145486888322382736754826914012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12531847145486888322382736754826914012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12531847145486888322382736754826914012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14674164773188921000700780310209487881102249 : Int) * 3 ≤ (4 : Int) * 12531847145486888322382736754826914012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6104894262380790287428606088679192406693253 rfl
  have hBridge42 : (q11EdgeS001G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12531847145486888322382736754826914012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12531847145486888322382736754826914012499999 rfl
  have hInt45 : (2 : Int) * 12531847145486888322382736754826914012500000 ≤ (14674164773188921000700780310209487881102249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18958800028592986357336867420974635618306747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14674164773188921000700780310209487881102249 : Int) - (Nat.log2 6265923572743444161191368377413457006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G006082P05LogDown_exact : rdn (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK) = q11EdgeS001G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogArgument = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := rfl
  have hInt10 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12531847145486888322382736754826914012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14674164773188921000700780310209487881102249 : Int) * 1 * (12531847145486888322382736754826914012500000 : Int) = (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK) = N3.frac (14674164773188921000700780310209487881102249) (12531847145486888322382736754826914012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12531847145486888322382736754826914012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287472996495 : Int) * 12531847145486888322382736754826914012500000 ≤ (14674164773188921000700780310209487881102249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4872047698060127596025112963000060896968224 rfl
  have hInt18 : (14674164773188921000700780310209487881102249 : Int) * 1099511627776 < ((1287472996495 : Int)+1) * 12531847145486888322382736754826914012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7659799447426760726357623791826853115531775 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK)) = N3.frac (1287472996495) 1099511627776 := root129_rdn_cert (1287472996495 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P05LogDown = N3.frac (1287472996495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287472996495 : Int) * 1099511627776 = (1287472996495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK)) = q11EdgeS001G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P05LogUp_exact : rup (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK) = q11EdgeS001G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogArgument = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := rfl
  have hInt10 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12531847145486888322382736754826914012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14674164773188921000700780310209487881102249 : Int) * 1 * (12531847145486888322382736754826914012500000 : Int) = (14674164773188921000700780310209487881102249 : Int) * 6265923572743444161191368377413457006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK) = N3.frac (14674164773188921000700780310209487881102249) (12531847145486888322382736754826914012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12531847145486888322382736754826914012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287472996496 : Int)-1) * 12531847145486888322382736754826914012500000 < (14674164773188921000700780310209487881102249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4872047698060127596025112963000060896968223 rfl
  have hInt18 : (14674164773188921000700780310209487881102249 : Int) * 1099511627776 ≤ (1287472996496 : Int) * 12531847145486888322382736754826914012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7659799447426760726357623791826853115531776 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK)) = N3.frac (1287472996496) 1099511627776 := root129_rup_cert (1287472996496 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P05LogUp = N3.frac (80467062281) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287472996496 : Int) * 68719476736 = (80467062281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P05LogArgument / pow2z q11EdgeS001G006082P05LogK)) = q11EdgeS001G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P05LogY_exact : logCoordinate q11EdgeS001G006082P05LogDown = q11EdgeS001G006082P05LogY := by
  have hBridge1 : q11EdgeS001G006082P05LogDown = N3.frac (1287472996495) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287472996495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187961368719 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P05LogDown - (1 : Rat)) = N3.frac (187961368719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287472996495 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386984624271 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P05LogDown + (1 : Rat)) = N3.frac (2386984624271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187961368719 : Int) * 1099511627776 * (2386984624271 : Int) = (187961368719 : Int) * 1099511627776 * (2386984624271 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P05LogDown - (1 : Rat)) / (q11EdgeS001G006082P05LogDown + (1 : Rat))) = N3.frac (187961368719) (2386984624271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P05LogDown = ((q11EdgeS001G006082P05LogDown - (1 : Rat)) / (q11EdgeS001G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P05LogDown = N3.frac (187961368719) (2386984624271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt23 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187961368719 : Int) * 2386984624271 = (187961368719 : Int) * 2386984624271 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P05LogDown = q11EdgeS001G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P05LogH0 : Rat := ((2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092 : Rat) / 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385)
def q11EdgeS001G006082P05LogH1 : Rat := ((407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561 : Rat) / 1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955)
def q11EdgeS001G006082P05LogH2 : Rat := ((14305959742821649118122951531058371485285925201946625882112693148648997503072 : Rat) / 71212865025197854090286478335875461377040429712532814519372847725496265911585)
def q11EdgeS001G006082P05LogH3 : Rat := ((358832027667469039004256167165025099815772187964791 : Rat) / 2499707603504324033709413866199290284238097483809037)
def q11EdgeS001G006082P05LogH4 : Rat := ((62992616846744316310404500 : Rat) / 564071864054110537185862659)
def q11EdgeS001G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P05LogP1 : Rat := ((35329476130719871700961 : Rat) / 5697695596506167042281441)
def q11EdgeS001G006082P05LogP2 : Rat := ((1248171883671105157052046510387704483408323521 : Rat) / 32463735110445766671550829431159614081014253036481)
def q11EdgeS001G006082P05LogP3 : Rat := ((44097258771193970033780192246885958357907228060538409385767654603681 : Rat) / 184968480584929491143601242430845354226079038214370946803565838248042249121)
def q11EdgeS001G006082P05LogP4 : Rat := ((1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441 : Rat) / 1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361)
def q11EdgeS001G006082P05LogP5 : Rat := ((55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801 : Rat) / 6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201)
def q11EdgeS001G006082P05LogP6 : Rat := ((1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761 : Rat) / 34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641)
theorem q11EdgeS001G006082P05LogH6_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 6 0 = q11EdgeS001G006082P05LogH6 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P05LogH5_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 5 1 = q11EdgeS001G006082P05LogH5 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5697695596506167042281441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH6)) = q11EdgeS001G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 5 0 q11EdgeS001G006082P05LogH6 q11EdgeS001G006082P05LogH5 q11EdgeS001G006082P05LogH6_exact hBridge32
theorem q11EdgeS001G006082P05LogH4_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 4 2 = q11EdgeS001G006082P05LogH4 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH4 = N3.frac (62992616846744316310404500) (564071864054110537185862659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62674651561567837465095851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (1 : Int) * (62674651561567837465095851 : Int) = (35329476130719871700961 : Int) * 5697695596506167042281441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH5) = N3.frac (35329476130719871700961) (62674651561567837465095851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62674651561567837465095851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564071864054110537185862659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62674651561567837465095851 + (35329476130719871700961 : Int) * 9) * (564071864054110537185862659 : Int) = (62992616846744316310404500 : Int) * 9 * 62674651561567837465095851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH5)) = N3.frac (62992616846744316310404500) (564071864054110537185862659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564071864054110537185862659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564071864054110537185862659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62992616846744316310404500 : Int) * 564071864054110537185862659 = (62992616846744316310404500 : Int) * 564071864054110537185862659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH5)) = q11EdgeS001G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 4 1 q11EdgeS001G006082P05LogH5 q11EdgeS001G006082P05LogH4 q11EdgeS001G006082P05LogH5_exact hBridge32
theorem q11EdgeS001G006082P05LogH3_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 3 3 = q11EdgeS001G006082P05LogH3 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH3 = N3.frac (358832027667469039004256167165025099815772187964791) (2499707603504324033709413866199290284238097483809037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH4 = N3.frac (62992616846744316310404500) (564071864054110537185862659) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564071864054110537185862659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357101086214903433387059123742755754891156783401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (62992616846744316310404500 : Int) * (357101086214903433387059123742755754891156783401291 : Int) = (247277350366515088171006203181334989230772080500 : Int) * 5697695596506167042281441 * 564071864054110537185862659 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH4) = N3.frac (247277350366515088171006203181334989230772080500) (357101086214903433387059123742755754891156783401291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357101086214903433387059123742755754891156783401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2499707603504324033709413866199290284238097483809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357101086214903433387059123742755754891156783401291 + (247277350366515088171006203181334989230772080500 : Int) * 7) * (2499707603504324033709413866199290284238097483809037 : Int) = (358832027667469039004256167165025099815772187964791 : Int) * 7 * 357101086214903433387059123742755754891156783401291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH4)) = N3.frac (358832027667469039004256167165025099815772187964791) (2499707603504324033709413866199290284238097483809037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2499707603504324033709413866199290284238097483809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2499707603504324033709413866199290284238097483809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358832027667469039004256167165025099815772187964791 : Int) * 2499707603504324033709413866199290284238097483809037 = (358832027667469039004256167165025099815772187964791 : Int) * 2499707603504324033709413866199290284238097483809037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH4)) = q11EdgeS001G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 3 2 q11EdgeS001G006082P05LogH4 q11EdgeS001G006082P05LogH3 q11EdgeS001G006082P05LogH4_exact hBridge32
theorem q11EdgeS001G006082P05LogH2_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 2 4 = q11EdgeS001G006082P05LogH2 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH2 = N3.frac (14305959742821649118122951531058371485285925201946625882112693148648997503072) (71212865025197854090286478335875461377040429712532814519372847725496265911585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH3 = N3.frac (358832027667469039004256167165025099815772187964791) (2499707603504324033709413866199290284238097483809037) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2499707603504324033709413866199290284238097483809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14242573005039570818057295667175092275408085942506562903874569545099253182317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (358832027667469039004256167165025099815772187964791 : Int) * (14242573005039570818057295667175092275408085942506562903874569545099253182317 : Int) = (12677347556415660013131172776655841975567851888012595647624720709948864151 : Int) * 5697695596506167042281441 * 2499707603504324033709413866199290284238097483809037 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH3) = N3.frac (12677347556415660013131172776655841975567851888012595647624720709948864151) (14242573005039570818057295667175092275408085942506562903874569545099253182317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14242573005039570818057295667175092275408085942506562903874569545099253182317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71212865025197854090286478335875461377040429712532814519372847725496265911585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14242573005039570818057295667175092275408085942506562903874569545099253182317 + (12677347556415660013131172776655841975567851888012595647624720709948864151 : Int) * 5) * (71212865025197854090286478335875461377040429712532814519372847725496265911585 : Int) = (14305959742821649118122951531058371485285925201946625882112693148648997503072 : Int) * 5 * 14242573005039570818057295667175092275408085942506562903874569545099253182317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH3)) = N3.frac (14305959742821649118122951531058371485285925201946625882112693148648997503072) (71212865025197854090286478335875461377040429712532814519372847725496265911585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71212865025197854090286478335875461377040429712532814519372847725496265911585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71212865025197854090286478335875461377040429712532814519372847725496265911585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14305959742821649118122951531058371485285925201946625882112693148648997503072 : Int) * 71212865025197854090286478335875461377040429712532814519372847725496265911585 = (14305959742821649118122951531058371485285925201946625882112693148648997503072 : Int) * 71212865025197854090286478335875461377040429712532814519372847725496265911585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH3)) = q11EdgeS001G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 2 3 q11EdgeS001G006082P05LogH3 q11EdgeS001G006082P05LogH2 q11EdgeS001G006082P05LogH3_exact hBridge32
theorem q11EdgeS001G006082P05LogH1_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 1 5 = q11EdgeS001G006082P05LogH1 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH1 = N3.frac (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561) (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH2 = N3.frac (14305959742821649118122951531058371485285925201946625882112693148648997503072) (71212865025197854090286478335875461377040429712532814519372847725496265911585) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71212865025197854090286478335875461377040429712532814519372847725496265911585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (14305959742821649118122951531058371485285925201946625882112693148648997503072 : Int) * (405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985 : Int) = (505422063261056846939904977181991963756278489748830147594698521567300470514418430323043882462852192 : Int) * 5697695596506167042281441 * 71212865025197854090286478335875461377040429712532814519372847725496265911585 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH2) = N3.frac (505422063261056846939904977181991963756278489748830147594698521567300470514418430323043882462852192) (405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985 + (505422063261056846939904977181991963756278489748830147594698521567300470514418430323043882462852192 : Int) * 3) * (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 : Int) = (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561 : Int) * 3 * 405749227468657847541067727207851642017322833401974690039932811799469245078360466414883807555992393985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH2)) = N3.frac (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561) (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561 : Int) * 1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 = (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561 : Int) * 1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH2)) = q11EdgeS001G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 1 4 q11EdgeS001G006082P05LogH2 q11EdgeS001G006082P05LogH1 q11EdgeS001G006082P05LogH2_exact hBridge32
theorem q11EdgeS001G006082P05LogH0_exact : hsum (q11EdgeS001G006082P05LogY ^ 2) 0 6 = q11EdgeS001G006082P05LogH0 := by
  have hBridge1 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt2 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge6 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge8 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P05LogH0 = N3.frac (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092) (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P05LogH1 = N3.frac (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561) (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955) := rfl
  have hInt19 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35329476130719871700961 : Int) * (407265493658441018081887442139397617908591668871221180482716907364171146489903721705852939203380950561 : Int) * (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) = (4796158845690579074999854688950901715012894506459480726633629507441749844105555390765566264544568413331739591377470705729707 : Int) * 5697695596506167042281441 * 1217247682405973542623203181623554926051968500205924070119798435398407735235081399244651422667977181955 := rfl
  have hBridge23 : ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH1) = N3.frac (4796158845690579074999854688950901715012894506459480726633629507441749844105555390765566264544568413331739591377470705729707) (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 + (4796158845690579074999854688950901715012894506459480726633629507441749844105555390765566264544568413331739591377470705729707 : Int) * 1) * (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) = (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092 : Int) * 1 * 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH1)) = N3.frac (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092) (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092 : Int) * 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 = (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092 : Int) * 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P05LogY ^ 2) * q11EdgeS001G006082P05LogH1)) = q11EdgeS001G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 0 5 q11EdgeS001G006082P05LogH1 q11EdgeS001G006082P05LogH0 q11EdgeS001G006082P05LogH1_exact hBridge32
theorem q11EdgeS001G006082P05LogP0_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P05LogP0 := by
  have hBridge1 : q11EdgeS001G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P05LogP1_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P05LogP1 := by
  have hBridge1 : q11EdgeS001G006082P05LogP1 = N3.frac (35329476130719871700961) (5697695596506167042281441) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35329476130719871700961 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 1 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP0 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35329476130719871700961 : Int) * 5697695596506167042281441 = (35329476130719871700961 : Int) * 5697695596506167042281441 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP0 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 0 q11EdgeS001G006082P05LogP0 q11EdgeS001G006082P05LogP1 q11EdgeS001G006082P05LogP0_exact hBridge19
theorem q11EdgeS001G006082P05LogP2_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P05LogP2 := by
  have hBridge1 : q11EdgeS001G006082P05LogP2 = N3.frac (1248171883671105157052046510387704483408323521) (32463735110445766671550829431159614081014253036481) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP1 = N3.frac (35329476130719871700961) (5697695596506167042281441) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32463735110445766671550829431159614081014253036481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35329476130719871700961 : Int) * (35329476130719871700961 : Int) * (32463735110445766671550829431159614081014253036481 : Int) = (1248171883671105157052046510387704483408323521 : Int) * 5697695596506167042281441 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP1 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (1248171883671105157052046510387704483408323521) (32463735110445766671550829431159614081014253036481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32463735110445766671550829431159614081014253036481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32463735110445766671550829431159614081014253036481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1248171883671105157052046510387704483408323521 : Int) * 32463735110445766671550829431159614081014253036481 = (1248171883671105157052046510387704483408323521 : Int) * 32463735110445766671550829431159614081014253036481 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP1 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 1 q11EdgeS001G006082P05LogP1 q11EdgeS001G006082P05LogP2 q11EdgeS001G006082P05LogP1_exact hBridge19
theorem q11EdgeS001G006082P05LogP3_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P05LogP3 := by
  have hBridge1 : q11EdgeS001G006082P05LogP3 = N3.frac (44097258771193970033780192246885958357907228060538409385767654603681) (184968480584929491143601242430845354226079038214370946803565838248042249121) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP2 = N3.frac (1248171883671105157052046510387704483408323521) (32463735110445766671550829431159614081014253036481) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (32463735110445766671550829431159614081014253036481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184968480584929491143601242430845354226079038214370946803565838248042249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1248171883671105157052046510387704483408323521 : Int) * (35329476130719871700961 : Int) * (184968480584929491143601242430845354226079038214370946803565838248042249121 : Int) = (44097258771193970033780192246885958357907228060538409385767654603681 : Int) * 32463735110445766671550829431159614081014253036481 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP2 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (44097258771193970033780192246885958357907228060538409385767654603681) (184968480584929491143601242430845354226079038214370946803565838248042249121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184968480584929491143601242430845354226079038214370946803565838248042249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184968480584929491143601242430845354226079038214370946803565838248042249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44097258771193970033780192246885958357907228060538409385767654603681 : Int) * 184968480584929491143601242430845354226079038214370946803565838248042249121 = (44097258771193970033780192246885958357907228060538409385767654603681 : Int) * 184968480584929491143601242430845354226079038214370946803565838248042249121 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP2 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 2 q11EdgeS001G006082P05LogP2 q11EdgeS001G006082P05LogP3 q11EdgeS001G006082P05LogP2_exact hBridge19
theorem q11EdgeS001G006082P05LogP4_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P05LogP4 := by
  have hBridge1 : q11EdgeS001G006082P05LogP4 = N3.frac (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441) (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP3 = N3.frac (44097258771193970033780192246885958357907228060538409385767654603681) (184968480584929491143601242430845354226079038214370946803565838248042249121) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (184968480584929491143601242430845354226079038214370946803565838248042249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44097258771193970033780192246885958357907228060538409385767654603681 : Int) * (35329476130719871700961 : Int) * (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 : Int) = (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441 : Int) * 184968480584929491143601242430845354226079038214370946803565838248042249121 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP3 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441) (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441 : Int) * 1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 = (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441 : Int) * 1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP3 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 3 q11EdgeS001G006082P05LogP3 q11EdgeS001G006082P05LogP4 q11EdgeS001G006082P05LogP3_exact hBridge19
theorem q11EdgeS001G006082P05LogP5_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P05LogP5 := by
  have hBridge1 : q11EdgeS001G006082P05LogP5 = N3.frac (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801) (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP4 = N3.frac (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441) (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1557933051187074864587709375570252342259412789817751220030822648892838428378817383801837441 : Int) * (35329476130719871700961 : Int) * (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 : Int) = (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801 : Int) * 1053894097321189214392383707033380888356682684160973220882942368310309727476260951726970928716863361 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP4 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801) (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801 : Int) * 6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 = (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801 : Int) * 6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP4 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 4 q11EdgeS001G006082P05LogP4 q11EdgeS001G006082P05LogP5 q11EdgeS001G006082P05LogP4_exact hBridge19
theorem q11EdgeS001G006082P05LogP6_exact : (q11EdgeS001G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P05LogP6 := by
  have hBridge1 : q11EdgeS001G006082P05LogP6 = N3.frac (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761) (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641) := rfl
  have hBridge2 : q11EdgeS001G006082P05LogP5 = N3.frac (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801) (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201) := rfl
  have hBridge3 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hInt4 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge8 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge10 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge9.trans hBridge8
  have hInt11 : (6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55040958545173341508515860938575238356096999158657226605276469590278427458462754641504469765688808017609885480801 : Int) * (35329476130719871700961 : Int) * (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 : Int) = (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761 : Int) * 6004767757490781642445119940721718014586326469123452141473049161811941726720072415141637866136494328027056164104550903183201 * 5697695596506167042281441 := rfl
  have hBridge15 : (q11EdgeS001G006082P05LogP5 * (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761) (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761 : Int) * 34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 = (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761 : Int) * 34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 := rfl
  have hBridge19 : (q11EdgeS001G006082P05LogP5 * (q11EdgeS001G006082P05LogY ^ 2)) = q11EdgeS001G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05LogY ^ 2) 5 q11EdgeS001G006082P05LogP5 q11EdgeS001G006082P05LogP6 q11EdgeS001G006082P05LogP5_exact hBridge19
def q11EdgeS001G006082P05LogPositive : QI := ⟨((935643112787 : Rat) / 1099511627776), ((935643112789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P05LogPositive_exact : logPos q11EdgeS001G006082P05LogArgument q11EdgeS001G006082P05LogK = q11EdgeS001G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P05LogArgument q11EdgeS001G006082P05LogK q11EdgeS001G006082P05LogDown q11EdgeS001G006082P05LogUp q11EdgeS001G006082P05LogY q11EdgeS001G006082P05LogH0 q11EdgeS001G006082P05LogP6 q11EdgeS001G006082P05LogPositive
    q11EdgeS001G006082P05LogDown_exact q11EdgeS001G006082P05LogUp_exact q11EdgeS001G006082P05LogY_exact q11EdgeS001G006082P05LogH0_exact q11EdgeS001G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05LogDown = N3.frac (1287472996495) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P05LogUp = N3.frac (80467062281) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G006082P05LogY = N3.frac (187961368719) (2386984624271) := rfl
  have hBridge7 : q11EdgeS001G006082P05LogH0 = N3.frac (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092) (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385) := rfl
  have hBridge8 : q11EdgeS001G006082P05LogP6 = N3.frac (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761) (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287472996495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287472996494 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386984624271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386984624270 rfl
  have hInt15 : (0 : Int) * 2386984624271 ≤ (187961368719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187961368719 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G006082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187961368719 : Int) * (2316631745479641511416371031866812337330748585118988555193757556805039314631333435220296144727094884703748362771629568431262092 : Int) * (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) = (435437273698239459635270963453628412636203043063837764311114946621724582214711115368074984651423669253500039096310838104391296480939300148 : Int) * 2386984624271 * 2311835586633950932341371177177861435615735690612529074467123927297597564787227879829530578462550316290416623180252097725532385 := rfl
  have hBridge21 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0) = N3.frac (435437273698239459635270963453628412636203043063837764311114946621724582214711115368074984651423669253500039096310838104391296480939300148) (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (435437273698239459635270963453628412636203043063837764311114946621724582214711115368074984651423669253500039096310838104391296480939300148 : Int) * (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) = (870874547396478919270541926907256825272406086127675528622229893243449164429422230736149969302847338507000078192621676208782592961878600296 : Int) * 1 * 5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) = N3.frac (870874547396478919270541926907256825272406086127675528622229893243449164429422230736149969302847338507000078192621676208782592961878600296) (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81666713684199458603409695461988715568193418491329292592047506733047213042345192134048421998079937281452802387228454103440727131978932143967707174122419920869711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187961368719 : Int) * (1944568231133643523987887122064120738191288866515690126412566328065507778849319178925186703233254856284611868089429905482922633178749761 : Int) * (81666713684199458603409695461988715568193418491329292592047506733047213042345192134048421998079937281452802387228454103440727131978932143967707174122419920869711 : Int) = (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 2386984624271 * 34213338809897438110153276686602224877224100438780858009053473573021944067644838457793379894020604018006116280013706779351676542167214145004225272641 := rfl
  have hBridge31 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) = N3.frac (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159) (81666713684199458603409695461988715568193418491329292592047506733047213042345192134048421998079937281452802387228454103440727131978932143967707174122419920869711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386984624271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187961368719 : Int) * (187961368719 : Int) * (5697695596506167042281441 : Int) = (35329476130719871700961 : Int) * 2386984624271 * 2386984624271 := rfl
  have hBridge36 : (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) = N3.frac (35329476130719871700961) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G006082P05LogY ^ 2) = (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogY) := pow_two q11EdgeS001G006082P05LogY
  have hBridge38 : (q11EdgeS001G006082P05LogY ^ 2) = N3.frac (35329476130719871700961) (5697695596506167042281441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5697695596506167042281441 - (35329476130719871700961 : Int) * 1) * (5697695596506167042281441 : Int) = (5662366120375447170580480 : Int) * 1 * 5697695596506167042281441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2)) = N3.frac (5662366120375447170580480) (5697695596506167042281441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81666713684199458603409695461988715568193418491329292592047506733047213042345192134048421998079937281452802387228454103440727131978932143967707174122419920869711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5697695596506167042281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81160326116996062855371844625871786529026760969851918800810947010754397282623181824255740683099732360194085677633403475485001961809749437915263990279543277486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5662366120375447170580480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 5697695596506167042281441 * (81160326116996062855371844625871786529026760969851918800810947010754397282623181824255740683099732360194085677633403475485001961809749437915263990279543277486080 : Int) = (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 81666713684199458603409695461988715568193418491329292592047506733047213042345192134048421998079937281452802387228454103440727131978932143967707174122419920869711 * (5662366120375447170580480 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))) = N3.frac (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159) (81160326116996062855371844625871786529026760969851918800810947010754397282623181824255740683099732360194085677633403475485001961809749437915263990279543277486080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81160326116996062855371844625871786529026760969851918800810947010754397282623181824255740683099732360194085677633403475485001961809749437915263990279543277486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * (40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 : Int) = (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 1 * 81160326116996062855371844625871786529026760969851918800810947010754397282623181824255740683099732360194085677633403475485001961809749437915263990279543277486080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2)))) = N3.frac (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159) (40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80467062281 : Int) * 1099511627776 - (1287472996495 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287472996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287472996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287472996495 : Int) = (1 : Int) * 1099511627776 * (1287472996495 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) / q11EdgeS001G006082P05LogDown) = N3.frac (1) (1287472996495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((870874547396478919270541926907256825272406086127675528622229893243449164429422230736149969302847338507000078192621676208782592961878600296 : Int) * 40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 - (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335) * (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) = (14089172949356692533338432873884599240680399322359980797300178688057733546550063353809514393619470372117706464970329405131256667650570762351828514842060947264799 : Int) * 5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 * 40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) = N3.frac (14089172949356692533338432873884599240680399322359980797300178688057733546550063353809514393619470372117706464970329405131256667650570762351828514842060947264799) (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14089172949356692533338432873884599240680399322359980797300178688057733546550063353809514393619470372117706464970329405131256667650570762351828514842060947264799 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688) * (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Int) = (36225714346318416113154952162276299652022926476826049766807132785227454927639200887986950192762104600216761930523849423446071806859270902205651875959601318502771787786943383723 : Int) * 89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogK : Rat) * L2.lo)) = N3.frac (36225714346318416113154952162276299652022926476826049766807132785227454927639200887986950192762104600216761930523849423446071806859270902205651875959601318502771787786943383723) (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((870874547396478919270541926907256825272406086127675528622229893243449164429422230736149969302847338507000078192621676208782592961878600296 : Int) * 40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 + (365503706291364385778193772640045958431707311792995204649380100304564825606259591732075352042341845504609285743760724530980940812661366862754126159 : Int) * 5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335) * (446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440 : Int) = (70445864746791503748230574385910116466400077622885401547360339334790954094957017195210909679115457518333463845452748429942646074192535392457021124281285327099493 : Int) * 5518315999137768235847118021664846549032527514991992414661971187142449843584605720794547987361735951574912333799966642596439493692667516335 * 40580163058498031427685922312935893264513380484925959400405473505377198641311590912127870341549866180097042838816701737742500980904874718957631995139771638743040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) = N3.frac (70445864746791503748230574385910116466400077622885401547360339334790954094957017195210909679115457518333463845452748429942646074192535392457021124281285327099493) (446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287472996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70445864746791503748230574385910116466400077622885401547360339334790954094957017195210909679115457518333463845452748429942646074192535392457021124281285327099493 : Int) * 1287472996495 + (1 : Int) * 446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440) * (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) = (14089172949427643065152335578501750065968919527578726144054700482083338575663172652179417894987045506291267020197443767942139504973086653425940432238669121645281 : Int) * 446381793643478345704545145442294825909647185334185553404460208559149185054427500033406573757048527981067471226983719115167510789953621908533951946537488026173440 * 1287472996495 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) / q11EdgeS001G006082P05LogDown)) = N3.frac (14089172949427643065152335578501750065968919527578726144054700482083338575663172652179417894987045506291267020197443767942139504973086653425940432238669121645281) (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14089172949427643065152335578501750065968919527578726144054700482083338575663172652179417894987045506291267020197443767942139504973086653425940432238669121645281 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688) * (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Int) = (36225714346352247963160664224800068312773043413656190983054906542729267929173663502085371927752444181792270939874875991099296910031531489372030574096216546565491509766708082517 : Int) * 89276358728695669140909029088458965181929437066837110680892041711829837010885500006681314751409705596213494245396743823033502157990724381706790389307497605234688 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) / q11EdgeS001G006082P05LogDown)) + ((q11EdgeS001G006082P05LogK : Rat) * L2.hi)) = N3.frac (36225714346352247963160664224800068312773043413656190983054906542729267929173663502085371927752444181792270939874875991099296910031531489372030574096216546565491509766708082517) (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935643112787 : Int) * 42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 ≤ (36225714346318416113154952162276299652022926476826049766807132785227454927639200887986950192762104600216761930523849423446071806859270902205651875959601318502771787786943383723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11857437969778188512384717558219553511265807703794205768970157573559510615435324463302594781212250517053975115545058164137541770194075400119072021240275429471756516829113090048 rfl
  have hInt114 : (36225714346318416113154952162276299652022926476826049766807132785227454927639200887986950192762104600216761930523849423446071806859270902205651875959601318502771787786943383723 : Int) * 1099511627776 < ((935643112787 : Int)+1) * 42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30712847221135807774440953203107696579299605326275675041239136608183079817153968066128421545410572051941259490910145761488021926662768730257166987333017114528243483170886909951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogK : Rat) * L2.lo))) = N3.frac (935643112787) 1099511627776 := root129_rdn_cert (935643112787 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935643112789 : Int)-1) * 42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 < (36225714346352247963160664224800068312773043413656190983054906542729267929173663502085371927752444181792270939874875991099296910031531489372030574096216546565491509766708082517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6485665249318136989026213668308897817155928970262468005755167980134294771617840445637947427680077475359167286109575723589757598291808997184380446897419421101005821282397192191 rfl
  have hInt118 : (36225714346352247963160664224800068312773043413656190983054906542729267929173663502085371927752444181792270939874875991099296910031531489372030574096216546565491509766708082517 : Int) * 1099511627776 ≤ (935643112789 : Int) * 42570285190913996286825670761327250090565413030069880810209294181742590432589292529431016326622822568995234606455203925625563696856844130376239008573292544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36084619941595859297799457093018352273409484059807412804454126201608295660971452083793068898942745093636067320345628202035806098565035133191858561675873122898994178717602807808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) / q11EdgeS001G006082P05LogDown)) + ((q11EdgeS001G006082P05LogK : Rat) * L2.hi))) = N3.frac (935643112789) 1099511627776 := root129_rup_cert (935643112789 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G006082P05LogPositive.lo = N3.frac (935643112787) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G006082P05LogPositive.hi = N3.frac (935643112789) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935643112787 : Int) * 1099511627776 = (935643112787 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogK : Rat) * L2.lo))) = q11EdgeS001G006082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935643112789 : Int) * 1099511627776 = (935643112789 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P05LogY * q11EdgeS001G006082P05LogP6) / ((1 : Rat) - (q11EdgeS001G006082P05LogY ^ 2))))) + ((q11EdgeS001G006082P05LogUp - q11EdgeS001G006082P05LogDown) / q11EdgeS001G006082P05LogDown)) + ((q11EdgeS001G006082P05LogK : Rat) * L2.hi))) = q11EdgeS001G006082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G006082P05LogValue : QI := ⟨((935643112787 : Rat) / 1099511627776), ((935643112789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P05LogValue_exact : logI q11EdgeS001G006082P05LogArgument = q11EdgeS001G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P05LogArgument q11EdgeS001G006082P05LogK q11EdgeS001G006082P05LogPositive q11EdgeS001G006082P05LogValue q11EdgeS001G006082P05LogK_exact q11EdgeS001G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05LogArgument = N3.frac (14674164773188921000700780310209487881102249) (6265923572743444161191368377413457006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6265923572743444161191368377413457006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6265923572743444161191368377413457006249999 rfl
  have hInt7 : (0 : Int) * 6265923572743444161191368377413457006250000 < (14674164773188921000700780310209487881102249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674164773188921000700780310209487881102248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P05LogPositive.lo = N3.frac (935643112787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P05LogPositive.hi = N3.frac (935643112789) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P05LogValue.lo = N3.frac (935643112787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P05LogValue.hi = N3.frac (935643112789) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935643112787 : Int) * 1099511627776 = (935643112787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P05LogPositive.lo = q11EdgeS001G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935643112789 : Int) * 1099511627776 = (935643112789 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P05LogPositive.hi = q11EdgeS001G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P05AtanMagnitude : Rat := ((3825237107598804727693 : Rat) / 204269047675000000000)
def q11EdgeS001G006082P05AtanReduced : Rat := ((204269047675000000000 : Rat) / 3825237107598804727693)
def q11EdgeS001G006082P05AtanRatio : Rat := ((204269047675000000000 : Rat) / 3825237107598804727693)
def q11EdgeS001G006082P05AtanDown : Rat := ((29357159673 : Rat) / 549755813888)
def q11EdgeS001G006082P05AtanUp : Rat := ((58714319347 : Rat) / 1099511627776)
def q11EdgeS001G006082P05AtanIndex : Nat := 0
theorem q11EdgeS001G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P05AtanArgument = q11EdgeS001G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P05AtanArgument = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (204269047675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204269047674999999999 rfl
  have hInt5 : (0 : Int) * 204269047675000000000 ≤ (3825237107598804727693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825237107598804727693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P05AtanMagnitude = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hInt8 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825237107598804727693 : Int) * 204269047675000000000 = (3825237107598804727693 : Int) * 204269047675000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P05AtanArgument = q11EdgeS001G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P05AtanMagnitude = q11EdgeS001G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P05AtanMagnitude = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (204269047675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204269047674999999999 rfl
  have hInt5 : (1 : Int) * 204269047675000000000 < (3825237107598804727693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3620968059923804727692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (204269047675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 204269047675000000000 * (3825237107598804727693 : Int) = (204269047675000000000 : Int) * 1 * (3825237107598804727693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P05AtanMagnitude) = N3.frac (204269047675000000000) (3825237107598804727693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P05AtanReduced = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hInt14 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (204269047675000000000 : Int) * 3825237107598804727693 = (204269047675000000000 : Int) * 3825237107598804727693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P05AtanMagnitude) = q11EdgeS001G006082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P05AtanIndex_exact : atIdx q11EdgeS001G006082P05AtanReduced = q11EdgeS001G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P05AtanReduced = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3825237107598804727693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3825237107598804727692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (204269047675000000000 : Int) * 8 < (1 : Int) * 3825237107598804727693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2191084726198804727692 rfl
  have hBridge13 : q11EdgeS001G006082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P05AtanIndex]
theorem q11EdgeS001G006082P05AtanRatio_exact : (q11EdgeS001G006082P05AtanReduced - (q11EdgeS001G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P05AtanReduced * ((q11EdgeS001G006082P05AtanIndex : Rat) / 4)) = q11EdgeS001G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P05AtanReduced = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((204269047675000000000 : Int) * 1 - (0 : Int) * 3825237107598804727693) * (3825237107598804727693 : Int) = (204269047675000000000 : Int) * 3825237107598804727693 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P05AtanReduced - ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (204269047675000000000) (3825237107598804727693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204269047675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3825237107598804727693 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P05AtanReduced * ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P05AtanReduced * ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (204269047675000000000 : Int) * 1 * (3825237107598804727693 : Int) = (204269047675000000000 : Int) * 3825237107598804727693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P05AtanReduced - ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P05AtanReduced * ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (204269047675000000000) (3825237107598804727693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P05AtanRatio = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hInt35 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3825237107598804727693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (204269047675000000000 : Int) * 3825237107598804727693 = (204269047675000000000 : Int) * 3825237107598804727693 := rfl
  have hBridge38 : ((q11EdgeS001G006082P05AtanReduced - ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P05AtanReduced * ((q11EdgeS001G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P05AtanDown_exact : rdn q11EdgeS001G006082P05AtanRatio = q11EdgeS001G006082P05AtanDown := by
  have hBridge1 : q11EdgeS001G006082P05AtanRatio = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hInt2 : 0 < (3825237107598804727693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58714319346 : Int) * 3825237107598804727693 ≤ (204269047675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3667014191138628151222 rfl
  have hInt4 : (204269047675000000000 : Int) * 1099511627776 < ((58714319346 : Int)+1) * 3825237107598804727693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158222916460176576470 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P05AtanRatio) = N3.frac (58714319346) 1099511627776 := root129_rdn_cert (58714319346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58714319346 : Int) * 549755813888 = (29357159673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P05AtanRatio) = q11EdgeS001G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P05AtanUp_exact : rup q11EdgeS001G006082P05AtanRatio = q11EdgeS001G006082P05AtanUp := by
  have hBridge1 : q11EdgeS001G006082P05AtanRatio = N3.frac (204269047675000000000) (3825237107598804727693) := rfl
  have hInt2 : 0 < (3825237107598804727693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58714319347 : Int)-1) * 3825237107598804727693 < (204269047675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3667014191138628151221 rfl
  have hInt4 : (204269047675000000000 : Int) * 1099511627776 ≤ (58714319347 : Int) * 3825237107598804727693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158222916460176576471 rfl
  have hBridge5 : (rup q11EdgeS001G006082P05AtanRatio) = N3.frac (58714319347) 1099511627776 := root129_rup_cert (58714319347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P05AtanUp = N3.frac (58714319347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58714319347 : Int) * 1099511627776 = (58714319347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P05AtanRatio) = q11EdgeS001G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P05AtanH0 : Rat := ((969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G006082P05AtanH1 : Rat := ((3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G006082P05AtanH2 : Rat := ((2121417633161878699839651099351712759895637194904416372386110105057083693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G006082P05AtanH3 : Rat := ((1002559058096656993907366806759511580276446457255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G006082P05AtanH4 : Rat := ((3316789418523636073239623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P05AtanP1 : Rat := ((861842824066017466929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082P05AtanP2 : Rat := ((742773053394088336267190240931721608691041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082P05AtanP3 : Rat := ((640153625977299872122173433733459205454571192388579478196083089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082P05AtanP4 : Rat := ((551711808848377202517048654759162858626864856254088412942347817381501327905393663681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082P05AtanP5 : Rat := ((475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082P05AtanP6 : Rat := ((409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082P05AtanH6_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 6 0 = q11EdgeS001G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P05AtanH5_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 5 1 = q11EdgeS001G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-861842824066017466929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH6)) = q11EdgeS001G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 5 0 q11EdgeS001G006082P05AtanH6 q11EdgeS001G006082P05AtanH5 q11EdgeS001G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f46a19458102fc02 : q11EdgeS001G006082P05AtanH4 = N3.frac (3316789418523636073239623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanH4_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 4 2 = q11EdgeS001G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH4 = N3.frac (3316789418523636073239623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f46a19458102fc02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-861842824066017466929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-861842824066017466929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH5) = N3.frac (-861842824066017466929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-861842824066017466929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316789418523636073239623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH5)) = N3.frac (3316789418523636073239623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316789418523636073239623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316789418523636073239623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH5)) = q11EdgeS001G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 4 1 q11EdgeS001G006082P05AtanH5 q11EdgeS001G006082P05AtanH4 q11EdgeS001G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bba3cb6443f3fed8 : q11EdgeS001G006082P05AtanH3 = N3.frac (1002559058096656993907366806759511580276446457255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanH3_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 3 3 = q11EdgeS001G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH3 = N3.frac (1002559058096656993907366806759511580276446457255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bba3cb6443f3fed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH4 = N3.frac (3316789418523636073239623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f46a19458102fc02
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-861842824066017466929 : Int) * (3316789418523636073239623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-317616795476966051095216533276142248143880863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH4) = N3.frac (-317616795476966051095216533276142248143880863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-317616795476966051095216533276142248143880863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002559058096656993907366806759511580276446457255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH4)) = N3.frac (1002559058096656993907366806759511580276446457255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002559058096656993907366806759511580276446457255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002559058096656993907366806759511580276446457255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH4)) = q11EdgeS001G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 3 2 q11EdgeS001G006082P05AtanH4 q11EdgeS001G006082P05AtanH3 q11EdgeS001G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_324d1bc2f5f6049d : q11EdgeS001G006082P05AtanH2 = N3.frac (2121417633161878699839651099351712759895637194904416372386110105057083693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanH2_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 2 4 = q11EdgeS001G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH2 = N3.frac (2121417633161878699839651099351712759895637194904416372386110105057083693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_324d1bc2f5f6049d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH3 = N3.frac (1002559058096656993907366806759511580276446457255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bba3cb6443f3fed8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-861842824066017466929 : Int) * (1002559058096656993907366806759511580276446457255 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-864048329922989338050741245922215891860873704812537320789471174619895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH3) = N3.frac (-864048329922989338050741245922215891860873704812537320789471174619895) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-864048329922989338050741245922215891860873704812537320789471174619895 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121417633161878699839651099351712759895637194904416372386110105057083693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH3)) = N3.frac (2121417633161878699839651099351712759895637194904416372386110105057083693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121417633161878699839651099351712759895637194904416372386110105057083693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121417633161878699839651099351712759895637194904416372386110105057083693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH3)) = q11EdgeS001G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 2 3 q11EdgeS001G006082P05AtanH3 q11EdgeS001G006082P05AtanH2 q11EdgeS001G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_adcb832a3f835ae2 : q11EdgeS001G006082P05AtanH1 = N3.frac (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanH1_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 1 5 = q11EdgeS001G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH1 = N3.frac (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_adcb832a3f835ae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH2 = N3.frac (2121417633161878699839651099351712759895637194904416372386110105057083693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_324d1bc2f5f6049d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-861842824066017466929 : Int) * (2121417633161878699839651099351712759895637194904416372386110105057083693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1828328563987680206255115031410158378279640095801778162455065386497379863859027770359812688797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH2) = N3.frac (-1828328563987680206255115031410158378279640095801778162455065386497379863859027770359812688797) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1828328563987680206255115031410158378279640095801778162455065386497379863859027770359812688797 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH2)) = N3.frac (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH2)) = q11EdgeS001G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 1 4 q11EdgeS001G006082P05AtanH2 q11EdgeS001G006082P05AtanH1 q11EdgeS001G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f937211a839e3b3c : q11EdgeS001G006082P05AtanH0 = N3.frac (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanH0_exact : hsum (-q11EdgeS001G006082P05AtanDown ^ 2) 0 6 = q11EdgeS001G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge8 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (-861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P05AtanH0 = N3.frac (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f937211a839e3b3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P05AtanH1 = N3.frac (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_adcb832a3f835ae2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-861842824066017466929 : Int) * (3206839267548468137983122767699822509716884677788029495315802846854392994883214368871890887990569 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-921263803556590247401798589552340677383312437707189876335681451813105716789753654361333335979959112020823277407130867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH1) = N3.frac (-921263803556590247401798589552340677383312437707189876335681451813105716789753654361333335979959112020823277407130867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-921263803556590247401798589552340677383312437707189876335681451813105716789753654361333335979959112020823277407130867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH1)) = N3.frac (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P05AtanDown ^ 2)) * q11EdgeS001G006082P05AtanH1)) = q11EdgeS001G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P05AtanDown ^ 2) 0 5 q11EdgeS001G006082P05AtanH1 q11EdgeS001G006082P05AtanH0 q11EdgeS001G006082P05AtanH1_exact hBridge33
theorem q11EdgeS001G006082P05AtanP0_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de1e1d93941a9bd5 : q11EdgeS001G006082P05AtanP1 = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP1_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP1 = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de1e1d93941a9bd5
  have hBridge2 : q11EdgeS001G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP0 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (861842824066017466929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (861842824066017466929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP0 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 0 q11EdgeS001G006082P05AtanP0 q11EdgeS001G006082P05AtanP1 q11EdgeS001G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_599104e95e71ee39 : q11EdgeS001G006082P05AtanP2 = N3.frac (742773053394088336267190240931721608691041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP2_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP2 = N3.frac (742773053394088336267190240931721608691041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_599104e95e71ee39
  have hBridge2 : q11EdgeS001G006082P05AtanP1 = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de1e1d93941a9bd5
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (861842824066017466929 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (742773053394088336267190240931721608691041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP1 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (742773053394088336267190240931721608691041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742773053394088336267190240931721608691041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (742773053394088336267190240931721608691041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP1 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 1 q11EdgeS001G006082P05AtanP1 q11EdgeS001G006082P05AtanP2 q11EdgeS001G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea897d2ef7979a41 : q11EdgeS001G006082P05AtanP3 = N3.frac (640153625977299872122173433733459205454571192388579478196083089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP3_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP3 = N3.frac (640153625977299872122173433733459205454571192388579478196083089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea897d2ef7979a41
  have hBridge2 : q11EdgeS001G006082P05AtanP2 = N3.frac (742773053394088336267190240931721608691041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_599104e95e71ee39
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742773053394088336267190240931721608691041 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (640153625977299872122173433733459205454571192388579478196083089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP2 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (640153625977299872122173433733459205454571192388579478196083089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640153625977299872122173433733459205454571192388579478196083089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (640153625977299872122173433733459205454571192388579478196083089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP2 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 2 q11EdgeS001G006082P05AtanP2 q11EdgeS001G006082P05AtanP3 q11EdgeS001G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76dd0a1d998f3ba6 : q11EdgeS001G006082P05AtanP4 = N3.frac (551711808848377202517048654759162858626864856254088412942347817381501327905393663681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP4_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP4 = N3.frac (551711808848377202517048654759162858626864856254088412942347817381501327905393663681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76dd0a1d998f3ba6
  have hBridge2 : q11EdgeS001G006082P05AtanP3 = N3.frac (640153625977299872122173433733459205454571192388579478196083089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea897d2ef7979a41
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (640153625977299872122173433733459205454571192388579478196083089 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (551711808848377202517048654759162858626864856254088412942347817381501327905393663681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP3 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (551711808848377202517048654759162858626864856254088412942347817381501327905393663681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551711808848377202517048654759162858626864856254088412942347817381501327905393663681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (551711808848377202517048654759162858626864856254088412942347817381501327905393663681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP3 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 3 q11EdgeS001G006082P05AtanP3 q11EdgeS001G006082P05AtanP4 q11EdgeS001G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fa1d477b48a891c : q11EdgeS001G006082P05AtanP5 = N3.frac (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP5_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP5 = N3.frac (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fa1d477b48a891c
  have hBridge2 : q11EdgeS001G006082P05AtanP4 = N3.frac (551711808848377202517048654759162858626864856254088412942347817381501327905393663681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76dd0a1d998f3ba6
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551711808848377202517048654759162858626864856254088412942347817381501327905393663681 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP4 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP4 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 4 q11EdgeS001G006082P05AtanP4 q11EdgeS001G006082P05AtanP5 q11EdgeS001G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62e281ea346a3a5c : q11EdgeS001G006082P05AtanP6 = N3.frac (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanP6_exact : (q11EdgeS001G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P05AtanP6 = N3.frac (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62e281ea346a3a5c
  have hBridge2 : q11EdgeS001G006082P05AtanP5 = N3.frac (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fa1d477b48a891c
  have hBridge3 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29357159673 : Int) * (29357159673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (861842824066017466929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P05AtanDown ^ 2) = (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanDown) := pow_two q11EdgeS001G006082P05AtanDown
  have hBridge10 : (q11EdgeS001G006082P05AtanDown ^ 2) = N3.frac (861842824066017466929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475488863408456212129499632305524753079136942459501772354617812744772932419333075229903186176786565905649 : Int) * (861842824066017466929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P05AtanP5 * (q11EdgeS001G006082P05AtanDown ^ 2)) = N3.frac (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P05AtanP5 * (q11EdgeS001G006082P05AtanDown ^ 2)) = q11EdgeS001G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P05AtanDown ^ 2) 5 q11EdgeS001G006082P05AtanP5 q11EdgeS001G006082P05AtanP6 q11EdgeS001G006082P05AtanP5_exact hBridge19
def q11EdgeS001G006082P05AtanSeries : QI := ⟨((111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Rat) / (5005 * 2 ^ 507)), ((111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G006082P05AtanShifted : QI := ⟨((111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Rat) / (5005 * 2 ^ 507)), ((111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G006082P05AtanPositive : QI := ⟨((60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G006082P05AtanValue : QI := ⟨((1668450221429 : Rat) / 1099511627776), ((1668450221431 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1336173d31828758 : q11EdgeS001G006082P05AtanSeries.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a080298961fb98e8 : q11EdgeS001G006082P05AtanSeries.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanSeries_exact : atser q11EdgeS001G006082P05AtanRatio = q11EdgeS001G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P05AtanRatio q11EdgeS001G006082P05AtanDown q11EdgeS001G006082P05AtanUp q11EdgeS001G006082P05AtanH0 q11EdgeS001G006082P05AtanP6 q11EdgeS001G006082P05AtanSeries
    q11EdgeS001G006082P05AtanDown_exact q11EdgeS001G006082P05AtanUp_exact q11EdgeS001G006082P05AtanH0_exact q11EdgeS001G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05AtanDown = N3.frac (29357159673) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P05AtanUp = N3.frac (58714319347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P05AtanH0 = N3.frac (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f937211a839e3b3c
  have hBridge7 : q11EdgeS001G006082P05AtanP6 = N3.frac (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62e281ea346a3a5c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29357159673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29357159673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29357159673 : Int) * (969944168875603377543153749477986303479781463186561416021910268028801478732901515810886187184384362277454490403752815373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (28474805839576365228752467071413884309762979941913454877976200204999751973980303518243919868802138015583509402773817639328450053029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) = N3.frac (28474805839576365228752467071413884309762979941913454877976200204999751973980303518243919868802138015583509402773817639328450053029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29357159673 : Int) * (409796664851884737657206573016358934636673718382415327137791279354896163228351531536351884475425499870684388774943661791781921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) = N3.frac (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat)) = N3.frac (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28474805839576365228752467071413884309762979941913454877976200204999751973980303518243919868802138015583509402773817639328450053029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) - ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat))) = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28474805839576365228752467071413884309762979941913454877976200204999751973980303518243919868802138015583509402773817639328450053029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12030466123519647138394329303186382485209000592155202034186668660568635098229787071886777276459516244319522453054429940800651133991671833 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111877765960926185302737350680324893237179682412979561275641282232040726139769586452374189647655988691636580906227761652014588806247133791649040128048528793 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) + ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat))) = N3.frac (111877765960926185302737350680324893237179682412979561275641282232040726139769586452374189647655988691636580906227761652014588806247133791649040128048528793) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58714319347 : Int) * 549755813888 - (29357159673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082P05AtanUp - q11EdgeS001G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((111877765960926185302737350680324893237179682412979561275641282232040726139769586452374189647655988691636580906227761652014588806247133791649040128048528793 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) + ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P05AtanUp - q11EdgeS001G006082P05AtanDown)) = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P05AtanSeries.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1336173d31828758
  have hBridge52 : q11EdgeS001G006082P05AtanSeries.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a080298961fb98e8
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) - ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat))) = q11EdgeS001G006082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanH0) + ((q11EdgeS001G006082P05AtanDown * q11EdgeS001G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P05AtanUp - q11EdgeS001G006082P05AtanDown)) = q11EdgeS001G006082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26d2b666fa509af7 : q11EdgeS001G006082P05AtanShifted.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4afb03821641f720 : q11EdgeS001G006082P05AtanShifted.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanShifted_exact : atanS q11EdgeS001G006082P05AtanReduced = q11EdgeS001G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P05AtanReduced q11EdgeS001G006082P05AtanRatio q11EdgeS001G006082P05AtanIndex q11EdgeS001G006082P05AtanSeries q11EdgeS001G006082P05AtanShifted
    q11EdgeS001G006082P05AtanIndex_exact q11EdgeS001G006082P05AtanRatio_exact q11EdgeS001G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05AtanSeries.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1336173d31828758
  have hBridge5 : q11EdgeS001G006082P05AtanSeries.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a080298961fb98e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P05AtanSeries.lo) = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P05AtanSeries.hi) = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P05AtanShifted.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d2b666fa509af7
  have hBridge17 : q11EdgeS001G006082P05AtanShifted.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4afb03821641f720
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P05AtanSeries.lo) = q11EdgeS001G006082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P05AtanSeries.hi) = q11EdgeS001G006082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6ca4709d0390fa9b : q11EdgeS001G006082P05AtanPositive.lo = N3.frac (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f64e43d7120f4081 : q11EdgeS001G006082P05AtanPositive.hi = N3.frac (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P05AtanPositive_exact : atanP q11EdgeS001G006082P05AtanMagnitude = q11EdgeS001G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P05AtanMagnitude q11EdgeS001G006082P05AtanReduced q11EdgeS001G006082P05AtanShifted q11EdgeS001G006082P05AtanPositive
    q11EdgeS001G006082P05AtanReduced_exact q11EdgeS001G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05AtanMagnitude = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (204269047675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204269047674999999999 rfl
  have hInt7 : (1 : Int) * 204269047675000000000 < (3825237107598804727693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3620968059923804727692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P05AtanShifted.lo = N3.frac (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d2b666fa509af7
  have hBridge24 : q11EdgeS001G006082P05AtanShifted.hi = N3.frac (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4afb03821641f720
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (111877765962833454772260243883213674259532562950122106893810005451040980117177421602861607485632323169887652355892670561958758746138700822688449047476993433 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P05AtanShifted.hi) = N3.frac (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (111877765960926176039278435570196596673546118959465047664710826272535159816034717814525164010719943338818078032400253525982299954336079375147666954461217383 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P05AtanShifted.lo) = N3.frac (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P05AtanPositive.lo = N3.frac (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ca4709d0390fa9b
  have hBridge46 : q11EdgeS001G006082P05AtanPositive.hi = N3.frac (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64e43d7120f4081
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P05AtanShifted.hi) = q11EdgeS001G006082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P05AtanShifted.lo) = q11EdgeS001G006082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P05AtanValue_exact : atanI q11EdgeS001G006082P05AtanArgument = q11EdgeS001G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P05AtanArgument q11EdgeS001G006082P05AtanMagnitude q11EdgeS001G006082P05AtanPositive q11EdgeS001G006082P05AtanValue
    q11EdgeS001G006082P05AtanMagnitude_exact q11EdgeS001G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05AtanArgument = N3.frac (3825237107598804727693) (204269047675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (204269047675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204269047674999999999 rfl
  have hInt7 : (0 : Int) * 204269047675000000000 ≤ (3825237107598804727693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825237107598804727693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P05AtanPositive.lo = N3.frac (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ca4709d0390fa9b
  have hBridge10 : q11EdgeS001G006082P05AtanPositive.hi = N3.frac (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64e43d7120f4081
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668450221429 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27384599898008061949371405427769897761624864368471343101708171405839965502189038468557957962170870727016522868906305369850047436427241377236697607419571749133473697234944 rfl
  have hInt13 : (60695346236258474937894731412927387993142617406382596825604060128702759501778965676441746066803751842443587973010207124895444588286524401170723780961215098924977402702219 : Int) * 1099511627776 < ((1668450221429 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12613739927480683312874723558123983480670773913866399260020034886447997512960854468919500075161039201060107634166053407984748386356343564735737159633228250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P05AtanPositive.lo) = N3.frac (1668450221429) 1099511627776 := root129_rdn_cert (1668450221429 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668450221431 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27384794386715168009032869768242692794448744385946170399788704549095691362843955844668690461300990525215298389187727119971678197819210434193394123067143023354471207927807 rfl
  have hInt17 : (60695346236294853392932175205427502419259802869859449716257279866335338645967190138924617680335929450271187786151662836873635563826685951063101764229639250174451392943733 : Int) * 1099511627776 ≤ (1668450221431 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12613545438773577253213259217651188447846893896391571961939501743192271652305937092808767576030919402861332113884631657863117624964374507779040643985656976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G006082P05AtanPositive.hi) = N3.frac (1668450221431) 1099511627776 := root129_rup_cert (1668450221431 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P05AtanValue.lo = N3.frac (1668450221429) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P05AtanValue.hi = N3.frac (1668450221431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668450221429 : Int) * 1099511627776 = (1668450221429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P05AtanPositive.lo) = q11EdgeS001G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668450221431 : Int) * 1099511627776 = (1668450221431 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P05AtanPositive.hi) = q11EdgeS001G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P05 : EV := ⟨⟨((-414582517917 : Rat) / 549755813888), ((-829165035831 : Rat) / 1099511627776)⟩, ⟨((935643112787 : Rat) / 2199023255552), ((935643112789 : Rat) / 2199023255552)⟩, ⟨((1668450221429 : Rat) / 1099511627776), ((1668450221431 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P05AtU_exact : edge q11EdgeS001G006082P05U q11EdgeS001G006082Y = q11EdgeS001G006082P05 := by
  refine q11Edge082_exact q11EdgeS001G006082P05U q11EdgeS001G006082Y q11EdgeS001G006082P05LogArgument q11EdgeS001G006082P05AtanArgument q11EdgeS001G006082P05LogValue q11EdgeS001G006082P05AtanValue q11EdgeS001G006082P05
    q11EdgeS001G006082P05LogArgument_exact q11EdgeS001G006082P05AtanArgument_exact q11EdgeS001G006082P05LogValue_exact q11EdgeS001G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P05U = N3.frac (3825237107598804727693) (2503182688647283722500) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (2503182688647283722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503182688647283722499 rfl
  have hInt18 : (0 : Int) * 2503182688647283722500 ≤ (3825237107598804727693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825237107598804727693 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P05LogValue.lo = N3.frac (935643112787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P05LogValue.hi = N3.frac (935643112789) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935643112787 : Int) * (2199023255552 : Int) = (935643112787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) = N3.frac (935643112787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935643112789 : Int) * (2199023255552 : Int) = (935643112789 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) = N3.frac (935643112789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P05AtanValue.lo = N3.frac (1668450221429) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P05AtanValue.hi = N3.frac (1668450221431) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935643112787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263380142765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263380142765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100911389046111648498753470464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3825237107598804727693 : Int) * (-1263380142765 : Int) * (1100911389046111648498753470464000 : Int) = (-966545720621630716643227857818229 : Int) * 2503182688647283722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-966545720621630716643227857818229) (1100911389046111648498753470464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1668450221429 : Int) * (8600870226922747253896511488 : Int) = (1065039805701389711336171875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.lo) = N3.frac (1065039805701389711336171875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100911389046111648498753470464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100911389046111648498753470464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-966545720621630716643227857818229 : Int) * 8600870226922747253896511488 + (1065039805701389711336171875 : Int) * 1100911389046111648498753470464000) * (1100911389046111648498753470464000 : Int) = (-830220625491852833592197857818229 : Int) * 1100911389046111648498753470464000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.lo)) = N3.frac (-830220625491852833592197857818229) (1100911389046111648498753470464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935643112789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263380142763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263380142763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3825237107598804727693 : Int) * (-1263380142763 : Int) * (5504556945230558242493767352320000 : Int) = (-4832728603100503109000941679635759 : Int) * 2503182688647283722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4832728603100503109000941679635759) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1668450221431 : Int) * (8600870226922747253896511488 : Int) = (1065039805702666392884140625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.hi) = N3.frac (1065039805702666392884140625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4832728603100503109000941679635759 : Int) * 8600870226922747253896511488 + (1065039805702666392884140625 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (-4151103127450796617555091679635759 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.hi)) = N3.frac (-4151103127450796617555091679635759) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100911389046111648498753470464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-829165035834 : Int) * 1100911389046111648498753470464000 ≤ (-830220625491852833592197857818229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721890416638213618433244891447296 rfl
  have hInt80 : (-830220625491852833592197857818229 : Int) * 1099511627776 < ((-829165035834 : Int)+1) * 1100911389046111648498753470464000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379020972407898030065508579016703 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.lo))) = N3.frac (-829165035834) 1099511627776 := root129_rdn_cert (-829165035834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-829165035831 : Int)-1) * 5504556945230558242493767352320000 < (-4151103127450796617555091679635759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910508322793761689857279462998015 rfl
  have hInt84 : (-4151103127450796617555091679635759 : Int) * 1099511627776 ≤ (-829165035831 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3594048622436796552636487889321984 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.hi))) = N3.frac (-829165035831) 1099511627776 := root129_rup_cert (-829165035831 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P05.g.lo = N3.frac (-414582517917) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-829165035834 : Int) * 549755813888 = (-414582517917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.lo))) = q11EdgeS001G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P05.g.hi = N3.frac (-829165035831) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-829165035831 : Int) * 1099511627776 = (-829165035831 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P05AtanValue.hi))) = q11EdgeS001G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P05.l.lo = N3.frac (935643112787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935643112787 : Int) * 2199023255552 = (935643112787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.lo) = q11EdgeS001G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P05.l.hi = N3.frac (935643112789) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935643112789 : Int) * 2199023255552 = (935643112789 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P05LogValue.hi) = q11EdgeS001G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P05.a.lo = N3.frac (1668450221429) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1668450221429 : Int) * 1099511627776 = (1668450221429 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P05AtanValue.lo = q11EdgeS001G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P05.a.hi = N3.frac (1668450221431) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1668450221431 : Int) * 1099511627776 = (1668450221431 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P05AtanValue.hi = q11EdgeS001G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P05_exact : edge (q11EdgeS001G006082X - pinnedEdge 5) q11EdgeS001G006082Y = q11EdgeS001G006082P05 := by
  rw [q11EdgeS001G006082P05U_exact]
  exact q11EdgeS001G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
