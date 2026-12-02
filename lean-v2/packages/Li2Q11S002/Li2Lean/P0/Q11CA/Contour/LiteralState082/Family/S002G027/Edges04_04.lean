/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P04U : Rat := ((8251261885999877860739 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082P04LogArgument : Rat := ((68978644548879480843944353002425999077626121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082P04AtanArgument : Rat := ((8251261885999877860739 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082P04U_exact : q11EdgeS002G027082X - pinnedEdge 4 = q11EdgeS002G027082P04U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (24 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (8251261885999877860739 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 4) = N3.frac (8251261885999877860739) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P04U = N3.frac (8251261885999877860739) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8251261885999877860739 : Int) * 5034145872028573805000 = (8251261885999877860739 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 4) = q11EdgeS002G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P04LogArgument_exact : q11EdgeS002G027082P04U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P04LogArgument := by
  have hBridge1 : q11EdgeS002G027082P04U = N3.frac (8251261885999877860739) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8251261885999877860739 : Int) * (8251261885999877860739 : Int) * (25342624660862329788976982382332178025000000 : Int) = (68083322711354261389941853002425999077626121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082P04U * q11EdgeS002G027082P04U) = N3.frac (68083322711354261389941853002425999077626121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04U ^ 2) = (q11EdgeS002G027082P04U * q11EdgeS002G027082P04U) := pow_two q11EdgeS002G027082P04U
  have hBridge8 : (q11EdgeS002G027082P04U ^ 2) = N3.frac (68083322711354261389941853002425999077626121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68083322711354261389941853002425999077626121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P04U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P04LogArgument = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 = (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P04U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P04AtanArgument_exact : q11EdgeS002G027082P04U / q11EdgeS002G027082Y = q11EdgeS002G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P04U = N3.frac (8251261885999877860739) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8251261885999877860739 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (8251261885999877860739 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P04U / q11EdgeS002G027082Y) = N3.frac (8251261885999877860739) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P04AtanArgument = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8251261885999877860739 : Int) * 946214477550000000000 = (8251261885999877860739 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P04U / q11EdgeS002G027082Y) = q11EdgeS002G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P04LogK : Int := 2
def q11EdgeS002G027082P04LogDown : Rat := ((46760906011 : Rat) / 68719476736)
def q11EdgeS002G027082P04LogUp : Rat := ((748174496177 : Rat) / 1099511627776)
def q11EdgeS002G027082P04LogY : Rat := ((-21958570725 : Rat) / 115480382747)
theorem q11EdgeS002G027082P04LogK_exact : logRed q11EdgeS002G027082P04LogArgument = q11EdgeS002G027082P04LogK := by
  have hBridge1 : q11EdgeS002G027082P04LogArgument = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2876006296927182478633005161404842713860281 : Int) * 68978644548879480843944353002425999077626121 + (-7828037495360549894854193496602899138792382 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P04LogArgument.num = (68978644548879480843944353002425999077626121 : Int) ∧ q11EdgeS002G027082P04LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (2876006296927182478633005161404842713860281) (-7828037495360549894854193496602899138792382) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68978644548879480843944353002425999077626121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68978644548879480843944353002425999077626121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68978644548879480843944353002425999077626121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50685249321724659577953964764664356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68978644548879480843944353002425999077626121 : Int) * 1 * (50685249321724659577953964764664356050000000 : Int) = (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P04LogArgument / pow2z (1 : Int)) = N3.frac (68978644548879480843944353002425999077626121) (50685249321724659577953964764664356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50685249321724659577953964764664356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50685249321724659577953964764664356049999999 rfl
  have hInt41 : (4 : Int) * 50685249321724659577953964764664356050000000 < (68978644548879480843944353002425999077626121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4194936359739804220017199948620573032878362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68978644548879480843944353002425999077626121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G027082P04LogDown_exact : rdn (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK) = q11EdgeS002G027082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogArgument = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68978644548879480843944353002425999077626121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK) = N3.frac (68978644548879480843944353002425999077626121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748174496176 : Int) * 101370498643449319155907929529328712100000000 ≤ (68978644548879480843944353002425999077626121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48001357309425032611741131915315953046736896 rfl
  have hInt18 : (68978644548879480843944353002425999077626121 : Int) * 1099511627776 < ((748174496176 : Int)+1) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53369141334024286544166797614012759053263103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK)) = N3.frac (748174496176) 1099511627776 := root129_rdn_cert (748174496176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P04LogDown = N3.frac (46760906011) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748174496176 : Int) * 68719476736 = (46760906011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK)) = q11EdgeS002G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P04LogUp_exact : rup (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK) = q11EdgeS002G027082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogArgument = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68978644548879480843944353002425999077626121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (68978644548879480843944353002425999077626121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK) = N3.frac (68978644548879480843944353002425999077626121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748174496177 : Int)-1) * 101370498643449319155907929529328712100000000 < (68978644548879480843944353002425999077626121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48001357309425032611741131915315953046736895 rfl
  have hInt18 : (68978644548879480843944353002425999077626121 : Int) * 1099511627776 ≤ (748174496177 : Int) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53369141334024286544166797614012759053263104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK)) = N3.frac (748174496177) 1099511627776 := root129_rup_cert (748174496177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P04LogUp = N3.frac (748174496177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748174496177 : Int) * 1099511627776 = (748174496177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P04LogArgument / pow2z q11EdgeS002G027082P04LogK)) = q11EdgeS002G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P04LogY_exact : logCoordinate q11EdgeS002G027082P04LogDown = q11EdgeS002G027082P04LogY := by
  have hBridge1 : q11EdgeS002G027082P04LogDown = N3.frac (46760906011) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46760906011 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21958570725 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P04LogDown - (1 : Rat)) = N3.frac (-21958570725) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46760906011 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115480382747 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P04LogDown + (1 : Rat)) = N3.frac (115480382747) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21958570725 : Int) * 68719476736 * (115480382747 : Int) = (-21958570725 : Int) * 68719476736 * (115480382747 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P04LogDown - (1 : Rat)) / (q11EdgeS002G027082P04LogDown + (1 : Rat))) = N3.frac (-21958570725) (115480382747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P04LogDown = ((q11EdgeS002G027082P04LogDown - (1 : Rat)) / (q11EdgeS002G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P04LogDown = N3.frac (-21958570725) (115480382747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt23 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21958570725 : Int) * 115480382747 = (-21958570725 : Int) * 115480382747 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P04LogDown = q11EdgeS002G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P04LogH0 : Rat := ((4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164 : Rat) / 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539)
def q11EdgeS002G027082P04LogH1 : Rat := ((355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171 : Rat) / 1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513)
def q11EdgeS002G027082P04LogH2 : Rat := ((26781340032193519109525541531297847015832627272700767186266103754144 : Rat) / 130440356561204878618325441343055477057519405092023582108320690130095)
def q11EdgeS002G027082P04LogH3 : Rat := ((2012896773974972910223227647715424287302376391 : Rat) / 13693787484030522130272329317769334858970682237)
def q11EdgeS002G027082P04LogH4 : Rat := ((151032516247893211156724 : Rat) / 1320236161139967911334891)
def q11EdgeS002G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P04LogP1 : Rat := ((482178828284827025625 : Rat) / 13335718799393615266009)
def q11EdgeS002G027082P04LogP2 : Rat := ((232496422446128706878303369526384406640625 : Rat) / 177841395896500287406134146984017335830788081)
def q11EdgeS002G027082P04LogP3 : Rat := ((112104852555488497493520183722757575860067315191329717041015625 : Rat) / 2371642846567361429424098933510099582863989183491337856514921638729)
def q11EdgeS002G027082P04LogP4 : Rat := ((54054586450248740400415468791763546496984929995220233322634363085652856597900390625 : Rat) / 31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561)
def q11EdgeS002G027082P04LogP5 : Rat := ((26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625 : Rat) / 421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049)
def q11EdgeS002G027082P04LogP6 : Rat := ((12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625 : Rat) / 5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441)
theorem q11EdgeS002G027082P04LogH6_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 6 0 = q11EdgeS002G027082P04LogH6 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P04LogH5_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 5 1 = q11EdgeS002G027082P04LogH5 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13335718799393615266009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH6)) = q11EdgeS002G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 5 0 q11EdgeS002G027082P04LogH6 q11EdgeS002G027082P04LogH5 q11EdgeS002G027082P04LogH6_exact hBridge32
theorem q11EdgeS002G027082P04LogH4_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 4 2 = q11EdgeS002G027082P04LogH4 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH4 = N3.frac (151032516247893211156724) (1320236161139967911334891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146692906793329767926099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (1 : Int) * (146692906793329767926099 : Int) = (482178828284827025625 : Int) * 13335718799393615266009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH5) = N3.frac (482178828284827025625) (146692906793329767926099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146692906793329767926099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1320236161139967911334891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146692906793329767926099 + (482178828284827025625 : Int) * 9) * (1320236161139967911334891 : Int) = (151032516247893211156724 : Int) * 9 * 146692906793329767926099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH5)) = N3.frac (151032516247893211156724) (1320236161139967911334891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1320236161139967911334891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1320236161139967911334891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151032516247893211156724 : Int) * 1320236161139967911334891 = (151032516247893211156724 : Int) * 1320236161139967911334891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH5)) = q11EdgeS002G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 4 1 q11EdgeS002G027082P04LogH5 q11EdgeS002G027082P04LogH4 q11EdgeS002G027082P04LogH5_exact hBridge32
theorem q11EdgeS002G027082P04LogH3_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 3 3 = q11EdgeS002G027082P04LogH3 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH3 = N3.frac (2012896773974972910223227647715424287302376391) (13693787484030522130272329317769334858970682237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH4 = N3.frac (151032516247893211156724) (1320236161139967911334891) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1320236161139967911334891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1956255354861503161467475616824190694138668891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (151032516247893211156724 : Int) * (1956255354861503161467475616824190694138668891 : Int) = (8091631301924249822250290127319084737672500 : Int) * 13335718799393615266009 * 1320236161139967911334891 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH4) = N3.frac (8091631301924249822250290127319084737672500) (1956255354861503161467475616824190694138668891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1956255354861503161467475616824190694138668891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13693787484030522130272329317769334858970682237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1956255354861503161467475616824190694138668891 + (8091631301924249822250290127319084737672500 : Int) * 7) * (13693787484030522130272329317769334858970682237 : Int) = (2012896773974972910223227647715424287302376391 : Int) * 7 * 1956255354861503161467475616824190694138668891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH4)) = N3.frac (2012896773974972910223227647715424287302376391) (13693787484030522130272329317769334858970682237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13693787484030522130272329317769334858970682237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13693787484030522130272329317769334858970682237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2012896773974972910223227647715424287302376391 : Int) * 13693787484030522130272329317769334858970682237 = (2012896773974972910223227647715424287302376391 : Int) * 13693787484030522130272329317769334858970682237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH4)) = q11EdgeS002G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 3 2 q11EdgeS002G027082P04LogH4 q11EdgeS002G027082P04LogH3 q11EdgeS002G027082P04LogH4_exact hBridge32
theorem q11EdgeS002G027082P04LogH2_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 2 4 = q11EdgeS002G027082P04LogH2 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH2 = N3.frac (26781340032193519109525541531297847015832627272700767186266103754144) (130440356561204878618325441343055477057519405092023582108320690130095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH3 = N3.frac (2012896773974972910223227647715424287302376391) (13693787484030522130272329317769334858970682237) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13693787484030522130272329317769334858970682237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26088071312240975723665088268611095411503881018404716421664138026019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (2012896773974972910223227647715424287302376391 : Int) * (26088071312240975723665088268611095411503881018404716421664138026019 : Int) = (138653743990508677172090652537350320865749250859210152920393145625 : Int) * 13335718799393615266009 * 13693787484030522130272329317769334858970682237 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH3) = N3.frac (138653743990508677172090652537350320865749250859210152920393145625) (26088071312240975723665088268611095411503881018404716421664138026019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26088071312240975723665088268611095411503881018404716421664138026019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130440356561204878618325441343055477057519405092023582108320690130095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26088071312240975723665088268611095411503881018404716421664138026019 + (138653743990508677172090652537350320865749250859210152920393145625 : Int) * 5) * (130440356561204878618325441343055477057519405092023582108320690130095 : Int) = (26781340032193519109525541531297847015832627272700767186266103754144 : Int) * 5 * 26088071312240975723665088268611095411503881018404716421664138026019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH3)) = N3.frac (26781340032193519109525541531297847015832627272700767186266103754144) (130440356561204878618325441343055477057519405092023582108320690130095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130440356561204878618325441343055477057519405092023582108320690130095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130440356561204878618325441343055477057519405092023582108320690130095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26781340032193519109525541531297847015832627272700767186266103754144 : Int) * 130440356561204878618325441343055477057519405092023582108320690130095 = (26781340032193519109525541531297847015832627272700767186266103754144 : Int) * 130440356561204878618325441343055477057519405092023582108320690130095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH3)) = q11EdgeS002G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 2 3 q11EdgeS002G027082P04LogH3 q11EdgeS002G027082P04LogH2 q11EdgeS002G027082P04LogH3_exact hBridge32
theorem q11EdgeS002G027082P04LogH1_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 1 5 = q11EdgeS002G027082P04LogH1 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH1 = N3.frac (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171) (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH2 = N3.frac (26781340032193519109525541531297847015832627272700767186266103754144) (130440356561204878618325441343055477057519405092023582108320690130095) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130440356561204878618325441343055477057519405092023582108320690130095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (26781340032193519109525541531297847015832627272700767186266103754144 : Int) * (347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171 : Int) = (2582679031324120547409610208798855958468889454799516365097452576523865749056496357588000 : Int) * 13335718799393615266009 * 130440356561204878618325441343055477057519405092023582108320690130095 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH2) = N3.frac (2582679031324120547409610208798855958468889454799516365097452576523865749056496357588000) (347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171 + (2582679031324120547409610208798855958468889454799516365097452576523865749056496357588000 : Int) * 3) * (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 : Int) = (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171 : Int) * 3 * 347903183038573241905412640161091491694450768523967021220445714616845869730748160848288171 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH2)) = N3.frac (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171) (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171 : Int) * 1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 = (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171 : Int) * 1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH2)) = q11EdgeS002G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 1 4 q11EdgeS002G027082P04LogH2 q11EdgeS002G027082P04LogH1 q11EdgeS002G027082P04LogH2_exact hBridge32
theorem q11EdgeS002G027082P04LogH0_exact : hsum (q11EdgeS002G027082P04LogY ^ 2) 0 6 = q11EdgeS002G027082P04LogH0 := by
  have hBridge1 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt2 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge6 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge8 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P04LogH0 = N3.frac (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164) (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P04LogH1 = N3.frac (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171) (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513) := rfl
  have hInt19 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482178828284827025625 : Int) * (355651220132545603547641470787488059569857436888365570315738072346417466977917649921052171 : Int) * (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) = (57162496200526640988469829688884132578562864506133796061531164746554417166380728687771390040946297978792960625 : Int) * 13335718799393615266009 * 1043709549115719725716237920483274475083352305571901063661337143850537609192244482544864513 := rfl
  have hBridge23 : ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH1) = N3.frac (57162496200526640988469829688884132578562864506133796061531164746554417166380728687771390040946297978792960625) (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 + (57162496200526640988469829688884132578562864506133796061531164746554417166380728687771390040946297978792960625 : Int) * 1) * (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) = (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164 : Int) * 1 * 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH1)) = N3.frac (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164) (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164 : Int) * 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 = (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164 : Int) * 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P04LogY ^ 2) * q11EdgeS002G027082P04LogH1)) = q11EdgeS002G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 0 5 q11EdgeS002G027082P04LogH1 q11EdgeS002G027082P04LogH0 q11EdgeS002G027082P04LogH1_exact hBridge32
theorem q11EdgeS002G027082P04LogP0_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P04LogP0 := by
  have hBridge1 : q11EdgeS002G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P04LogP1_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P04LogP1 := by
  have hBridge1 : q11EdgeS002G027082P04LogP1 = N3.frac (482178828284827025625) (13335718799393615266009) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (482178828284827025625 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 1 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP0 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482178828284827025625 : Int) * 13335718799393615266009 = (482178828284827025625 : Int) * 13335718799393615266009 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP0 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 0 q11EdgeS002G027082P04LogP0 q11EdgeS002G027082P04LogP1 q11EdgeS002G027082P04LogP0_exact hBridge19
theorem q11EdgeS002G027082P04LogP2_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P04LogP2 := by
  have hBridge1 : q11EdgeS002G027082P04LogP2 = N3.frac (232496422446128706878303369526384406640625) (177841395896500287406134146984017335830788081) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP1 = N3.frac (482178828284827025625) (13335718799393615266009) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177841395896500287406134146984017335830788081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482178828284827025625 : Int) * (482178828284827025625 : Int) * (177841395896500287406134146984017335830788081 : Int) = (232496422446128706878303369526384406640625 : Int) * 13335718799393615266009 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP1 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (232496422446128706878303369526384406640625) (177841395896500287406134146984017335830788081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177841395896500287406134146984017335830788081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177841395896500287406134146984017335830788081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232496422446128706878303369526384406640625 : Int) * 177841395896500287406134146984017335830788081 = (232496422446128706878303369526384406640625 : Int) * 177841395896500287406134146984017335830788081 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP1 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 1 q11EdgeS002G027082P04LogP1 q11EdgeS002G027082P04LogP2 q11EdgeS002G027082P04LogP1_exact hBridge19
theorem q11EdgeS002G027082P04LogP3_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P04LogP3 := by
  have hBridge1 : q11EdgeS002G027082P04LogP3 = N3.frac (112104852555488497493520183722757575860067315191329717041015625) (2371642846567361429424098933510099582863989183491337856514921638729) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP2 = N3.frac (232496422446128706878303369526384406640625) (177841395896500287406134146984017335830788081) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (177841395896500287406134146984017335830788081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2371642846567361429424098933510099582863989183491337856514921638729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232496422446128706878303369526384406640625 : Int) * (482178828284827025625 : Int) * (2371642846567361429424098933510099582863989183491337856514921638729 : Int) = (112104852555488497493520183722757575860067315191329717041015625 : Int) * 177841395896500287406134146984017335830788081 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP2 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (112104852555488497493520183722757575860067315191329717041015625) (2371642846567361429424098933510099582863989183491337856514921638729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2371642846567361429424098933510099582863989183491337856514921638729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2371642846567361429424098933510099582863989183491337856514921638729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112104852555488497493520183722757575860067315191329717041015625 : Int) * 2371642846567361429424098933510099582863989183491337856514921638729 = (112104852555488497493520183722757575860067315191329717041015625 : Int) * 2371642846567361429424098933510099582863989183491337856514921638729 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP2 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 2 q11EdgeS002G027082P04LogP2 q11EdgeS002G027082P04LogP3 q11EdgeS002G027082P04LogP2_exact hBridge19
theorem q11EdgeS002G027082P04LogP4_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P04LogP4 := by
  have hBridge1 : q11EdgeS002G027082P04LogP4 = N3.frac (54054586450248740400415468791763546496984929995220233322634363085652856597900390625) (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP3 = N3.frac (112104852555488497493520183722757575860067315191329717041015625) (2371642846567361429424098933510099582863989183491337856514921638729) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (2371642846567361429424098933510099582863989183491337856514921638729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112104852555488497493520183722757575860067315191329717041015625 : Int) * (482178828284827025625 : Int) * (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 : Int) = (54054586450248740400415468791763546496984929995220233322634363085652856597900390625 : Int) * 2371642846567361429424098933510099582863989183491337856514921638729 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP3 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (54054586450248740400415468791763546496984929995220233322634363085652856597900390625) (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54054586450248740400415468791763546496984929995220233322634363085652856597900390625 : Int) * 31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 = (54054586450248740400415468791763546496984929995220233322634363085652856597900390625 : Int) * 31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP3 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 3 q11EdgeS002G027082P04LogP3 q11EdgeS002G027082P04LogP4 q11EdgeS002G027082P04LogP3_exact hBridge19
theorem q11EdgeS002G027082P04LogP5_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P04LogP5 := by
  have hBridge1 : q11EdgeS002G027082P04LogP5 = N3.frac (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625) (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP4 = N3.frac (54054586450248740400415468791763546496984929995220233322634363085652856597900390625) (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54054586450248740400415468791763546496984929995220233322634363085652856597900390625 : Int) * (482178828284827025625 : Int) * (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 : Int) = (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625 : Int) * 31627562094415749264128421832826499244950069865815183747313246783349624520977105531662561 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP4 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625) (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625 : Int) * 421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 = (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625 : Int) * 421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP4 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 4 q11EdgeS002G027082P04LogP4 q11EdgeS002G027082P04LogP5 q11EdgeS002G027082P04LogP4_exact hBridge19
theorem q11EdgeS002G027082P04LogP6_exact : (q11EdgeS002G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P04LogP6 := by
  have hBridge1 : q11EdgeS002G027082P04LogP6 = N3.frac (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625) (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441) := rfl
  have hBridge2 : q11EdgeS002G027082P04LogP5 = N3.frac (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625) (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049) := rfl
  have hBridge3 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hInt4 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge8 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge10 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge9.trans hBridge8
  have hInt11 : (421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26063977158001825034762357224736232393237722525794943346381807589271014636330477868369312381744384765625 : Int) * (482178828284827025625 : Int) * (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 : Int) = (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625 : Int) * 421776274401489011650317431706265336047505318354560212758840509356771784985663382135073977046628463320041189049 * 13335718799393615266009 := rfl
  have hBridge15 : (q11EdgeS002G027082P04LogP5 * (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625) (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625 : Int) * 5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 = (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625 : Int) * 5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 := rfl
  have hBridge19 : (q11EdgeS002G027082P04LogP5 * (q11EdgeS002G027082P04LogY ^ 2)) = q11EdgeS002G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04LogY ^ 2) 5 q11EdgeS002G027082P04LogP5 q11EdgeS002G027082P04LogP6 q11EdgeS002G027082P04LogP5_exact hBridge19
def q11EdgeS002G027082P04LogPositive : QI := ⟨((550475559301 : Rat) / 549755813888), ((1100951120543 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P04LogPositive_exact : logPos q11EdgeS002G027082P04LogArgument q11EdgeS002G027082P04LogK = q11EdgeS002G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P04LogArgument q11EdgeS002G027082P04LogK q11EdgeS002G027082P04LogDown q11EdgeS002G027082P04LogUp q11EdgeS002G027082P04LogY q11EdgeS002G027082P04LogH0 q11EdgeS002G027082P04LogP6 q11EdgeS002G027082P04LogPositive
    q11EdgeS002G027082P04LogDown_exact q11EdgeS002G027082P04LogUp_exact q11EdgeS002G027082P04LogY_exact q11EdgeS002G027082P04LogH0_exact q11EdgeS002G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04LogDown = N3.frac (46760906011) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G027082P04LogUp = N3.frac (748174496177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P04LogY = N3.frac (-21958570725) (115480382747) := rfl
  have hBridge7 : q11EdgeS002G027082P04LogH0 = N3.frac (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164) (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539) := rfl
  have hBridge8 : q11EdgeS002G027082P04LogP6 = N3.frac (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625) (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46760906011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46760906010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115480382747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115480382746 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21958570725 : Int) * 1 < (0 : Int) * 115480382747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21958570724 rfl
  have hBridge16 : q11EdgeS002G027082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082P04LogY) = N3.frac (21958570725) (115480382747) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21958570725) (115480382747))
  have hInt18 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21958570725 : Int) * (4696701514616905769141961578457802829101121366406296136408776767671044052008677932173585137553859394499246040164 : Int) * (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) = (-103132852382929946612364285885798299850922061701041292796626372163641514350623132687380422219785275010817370132117384598900 : Int) * 115480382747 * 4639539018416379128153491748768918696522558501900162340347245602924489634842297203485813747512913096520453079539 := rfl
  have hBridge22 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0) = N3.frac (-103132852382929946612364285885798299850922061701041292796626372163641514350623132687380422219785275010817370132117384598900) (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-103132852382929946612364285885798299850922061701041292796626372163641514350623132687380422219785275010817370132117384598900 : Int) * (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) = (-206265704765859893224728571771596599701844123402082585593252744327283028701246265374760844439570550021634740264234769197800 : Int) * 1 * 535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) = N3.frac (-206265704765859893224728571771596599701844123402082585593252744327283028701246265374760844439570550021634740264234769197800) (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649541329975673042363674733911045767628523057574718778358023050521143884131471163761339989524314922535270411093321780919965636327428569791836427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21958570725 : Int) * (12567497966487815906994373158113673581542350920611681421656014075931517572979790800142104391177917556588854849338531494140625 : Int) * (649541329975673042363674733911045767628523057574718778358023050521143884131471163761339989524314922535270411093321780919965636327428569791836427 : Int) = (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 115480382747 * 5624689791674137066701895262909071483981120352033662959210481482395115533842967890257264437366845459709657461041371144079358792735441 := rfl
  have hBridge32 : ((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) = N3.frac (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125) (649541329975673042363674733911045767628523057574718778358023050521143884131471163761339989524314922535270411093321780919965636327428569791836427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115480382747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21958570725 : Int) * (-21958570725 : Int) * (13335718799393615266009 : Int) = (482178828284827025625 : Int) * 115480382747 * 115480382747 := rfl
  have hBridge37 : (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) = N3.frac (482178828284827025625) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082P04LogY ^ 2) = (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogY) := pow_two q11EdgeS002G027082P04LogY
  have hBridge39 : (q11EdgeS002G027082P04LogY ^ 2) = N3.frac (482178828284827025625) (13335718799393615266009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13335718799393615266009 - (482178828284827025625 : Int) * 1) * (13335718799393615266009 : Int) = (12853539971108788240384 : Int) * 1 * 13335718799393615266009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2)) = N3.frac (12853539971108788240384) (13335718799393615266009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (649541329975673042363674733911045767628523057574718778358023050521143884131471163761339989524314922535270411093321780919965636327428569791836427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13335718799393615266009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (626055900946944615160347783431177429415567917228838241459805465441852229850687156620170733429833448677775286228081352167776306525704606084759552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12853539971108788240384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 13335718799393615266009 * (626055900946944615160347783431177429415567917228838241459805465441852229850687156620170733429833448677775286228081352167776306525704606084759552 : Int) = (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 649541329975673042363674733911045767628523057574718778358023050521143884131471163761339989524314922535270411093321780919965636327428569791836427 * (12853539971108788240384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))) = N3.frac (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125) (626055900946944615160347783431177429415567917228838241459805465441852229850687156620170733429833448677775286228081352167776306525704606084759552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (626055900946944615160347783431177429415567917228838241459805465441852229850687156620170733429833448677775286228081352167776306525704606084759552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * (313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 : Int) = (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 1 * 626055900946944615160347783431177429415567917228838241459805465441852229850687156620170733429833448677775286228081352167776306525704606084759552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2)))) = N3.frac (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125) (313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G027082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((748174496177 : Int) * 68719476736 - (46760906011 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748174496176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46760906011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (748174496176 : Int) = (1 : Int) * 1099511627776 * (46760906011 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) / q11EdgeS002G027082P04LogDown) = N3.frac (1) (748174496176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-206265704765859893224728571771596599701844123402082585593252744327283028701246265374760844439570550021634740264234769197800 : Int) * 313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 - (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633) * (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) = (-1325622243474059530679022401585953377641478583324462569898558343006580923807191861713886217390724581248616995723343850583749436605545721362211975 : Int) * 535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 * 313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) = N3.frac (-1325622243474059530679022401585953377641478583324462569898558343006580923807191861713886217390724581248616995723343850583749436605545721362211975) (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1325622243474059530679022401585953377641478583324462569898558343006580923807191861713886217390724581248616995723343850583749436605545721362211975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) * (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Int) = (1644046528474398647275062902244703192576303069059182116065014902742043444889927921682919915876459066290807453485203566598276234548952674991234452731274428844237 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogK : Rat) * L2.lo)) = N3.frac (1644046528474398647275062902244703192576303069059182116065014902742043444889927921682919915876459066290807453485203566598276234548952674991234452731274428844237) (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-206265704765859893224728571771596599701844123402082585593252744327283028701246265374760844439570550021634740264234769197800 : Int) * 313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 + (275964292933416385444515965169480708929861767273020466758602131707937748882857085280624739324013368724575558955959363281726837158203125 : Int) * 535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633) * (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) = (-1325622237402845086143861921806602143912902986867503689892108074317334026232561386291030341216980316120322883782681553552643444407555303881743225 : Int) * 535775741616364143533027390512341097131749393719129673844735203112932845571222748043269514147545623711130875539018554313633 * 313027950473472307580173891715588714707783958614419120729902732720926114925343578310085366714916724338887643114040676083888153262852303042379776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) = N3.frac (-1325622237402845086143861921806602143912902986867503689892108074317334026232561386291030341216980316120322883782681553552643444407555303881743225) (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748174496176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1325622237402845086143861921806602143912902986867503689892108074317334026232561386291030341216980316120322883782681553552643444407555303881743225 : Int) * 748174496176 + (1 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) * (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) = (-1325622237398242807567397061456799338836657535474348443793525094799841457674261458358285100933826135007967848237667095029411582282126796957850489 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 * 748174496176 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) / q11EdgeS002G027082P04LogDown)) = N3.frac (-1325622237398242807567397061456799338836657535474348443793525094799841457674261458358285100933826135007967848237667095029411582282126796957850489) (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1325622237398242807567397061456799338836657535474348443793525094799841457674261458358285100933826135007967848237667095029411582282126796957850489 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536) * (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Int) = (1644046531371573827289917311958243474621469501186112866830149950319070139563937370437927416994764274956402997133639599603892128137938031931602640336075011094323 : Int) * 3443307455208195383381912808871475861785623544758610328028930059930187264178779361410939033864083967727764074254447436922769685891375333466177536 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) / q11EdgeS002G027082P04LogDown)) + ((q11EdgeS002G027082P04LogK : Rat) * L2.hi)) = N3.frac (1644046531371573827289917311958243474621469501186112866830149950319070139563937370437927416994764274956402997133639599603892128137938031931602640336075011094323) (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100951118602 : Int) * 1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 ≤ (1644046528474398647275062902244703192576303069059182116065014902742043444889927921682919915876459066290807453485203566598276234548952674991234452731274428844237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1271075300095711819829133619206066331837701439307235689568025948809981424502727021352048255223123294391183917653736205244916918283848523080076361491710226726912 rfl
  have hInt115 : (1644046528474398647275062902244703192576303069059182116065014902742043444889927921682919915876459066290807453485203566598276234548952674991234452731274428844237 : Int) * 1099511627776 < ((1100951118602 : Int)+1) * 1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370821641665398191930582800429456444663774631458550637807829525628775167379396621288513341582489254307128877152957557020655479850085180087923638508289773273087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogK : Rat) * L2.lo))) = N3.frac (1100951118602) 1099511627776 := root129_rdn_cert (1100951118602 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100951120543 : Int)-1) * 1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 < (1644046531371573827289917311958243474621469501186112866830149950319070139563937370437927416994764274956402997133639599603892128137938031931602640336075011094323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468806413900684889765580905518970059689975774285154210292231340847271854205614484340450782623075865007922519284630319476557052185069295281311143156340802715647 rfl
  have hInt119 : (1644046531371573827289917311958243474621469501186112866830149950319070139563937370437927416994764274956402997133639599603892128137938031931602640336075011094323 : Int) * 1099511627776 ≤ (1100951120543 : Int) * 1641896941761110011759716419635522776501476070765786327375855474438756591882123642640561596805612548698312794806693762265572398133933703168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173090527860425121994135514116552716811500296480632117083624133591484737676509158300110814182536683690390275522063442789015345948864407886688856843659197284352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) / q11EdgeS002G027082P04LogDown)) + ((q11EdgeS002G027082P04LogK : Rat) * L2.hi))) = N3.frac (1100951120543) 1099511627776 := root129_rup_cert (1100951120543 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082P04LogPositive.lo = N3.frac (550475559301) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G027082P04LogPositive.hi = N3.frac (1100951120543) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100951118602 : Int) * 549755813888 = (550475559301 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogK : Rat) * L2.lo))) = q11EdgeS002G027082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100951120543 : Int) * 1099511627776 = (1100951120543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082P04LogY * q11EdgeS002G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P04LogY) * q11EdgeS002G027082P04LogP6) / ((1 : Rat) - (q11EdgeS002G027082P04LogY ^ 2))))) + ((q11EdgeS002G027082P04LogUp - q11EdgeS002G027082P04LogDown) / q11EdgeS002G027082P04LogDown)) + ((q11EdgeS002G027082P04LogK : Rat) * L2.hi))) = q11EdgeS002G027082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082P04LogValue : QI := ⟨((550475559301 : Rat) / 549755813888), ((1100951120543 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P04LogValue_exact : logI q11EdgeS002G027082P04LogArgument = q11EdgeS002G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P04LogArgument q11EdgeS002G027082P04LogK q11EdgeS002G027082P04LogPositive q11EdgeS002G027082P04LogValue q11EdgeS002G027082P04LogK_exact q11EdgeS002G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04LogArgument = N3.frac (68978644548879480843944353002425999077626121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (68978644548879480843944353002425999077626121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68978644548879480843944353002425999077626120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P04LogPositive.lo = N3.frac (550475559301) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G027082P04LogPositive.hi = N3.frac (1100951120543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082P04LogValue.lo = N3.frac (550475559301) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G027082P04LogValue.hi = N3.frac (1100951120543) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (550475559301 : Int) * 549755813888 = (550475559301 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G027082P04LogPositive.lo = q11EdgeS002G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1100951120543 : Int) * 1099511627776 = (1100951120543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082P04LogPositive.hi = q11EdgeS002G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P04AtanMagnitude : Rat := ((8251261885999877860739 : Rat) / 946214477550000000000)
def q11EdgeS002G027082P04AtanReduced : Rat := ((946214477550000000000 : Rat) / 8251261885999877860739)
def q11EdgeS002G027082P04AtanRatio : Rat := ((946214477550000000000 : Rat) / 8251261885999877860739)
def q11EdgeS002G027082P04AtanDown : Rat := ((126086631937 : Rat) / 1099511627776)
def q11EdgeS002G027082P04AtanUp : Rat := ((63043315969 : Rat) / 549755813888)
def q11EdgeS002G027082P04AtanIndex : Nat := 0
theorem q11EdgeS002G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P04AtanArgument = q11EdgeS002G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P04AtanArgument = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (8251261885999877860739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251261885999877860739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P04AtanMagnitude = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8251261885999877860739 : Int) * 946214477550000000000 = (8251261885999877860739 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P04AtanArgument = q11EdgeS002G027082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P04AtanMagnitude = q11EdgeS002G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P04AtanMagnitude = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (8251261885999877860739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305047408449877860738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (8251261885999877860739 : Int) = (946214477550000000000 : Int) * 1 * (8251261885999877860739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P04AtanMagnitude) = N3.frac (946214477550000000000) (8251261885999877860739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P04AtanReduced = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hInt14 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 8251261885999877860739 = (946214477550000000000 : Int) * 8251261885999877860739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P04AtanMagnitude) = q11EdgeS002G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P04AtanIndex_exact : atIdx q11EdgeS002G027082P04AtanReduced = q11EdgeS002G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P04AtanReduced = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8251261885999877860739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8251261885999877860738 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 8251261885999877860739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681546065599877860738 rfl
  have hBridge13 : q11EdgeS002G027082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P04AtanIndex]
theorem q11EdgeS002G027082P04AtanRatio_exact : (q11EdgeS002G027082P04AtanReduced - (q11EdgeS002G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P04AtanReduced * ((q11EdgeS002G027082P04AtanIndex : Rat) / 4)) = q11EdgeS002G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P04AtanReduced = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 8251261885999877860739) * (8251261885999877860739 : Int) = (946214477550000000000 : Int) * 8251261885999877860739 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P04AtanReduced - ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (8251261885999877860739) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8251261885999877860739 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P04AtanReduced * ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P04AtanReduced * ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (8251261885999877860739 : Int) = (946214477550000000000 : Int) * 8251261885999877860739 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P04AtanReduced - ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P04AtanReduced * ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (8251261885999877860739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P04AtanRatio = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hInt35 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8251261885999877860739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 8251261885999877860739 = (946214477550000000000 : Int) * 8251261885999877860739 := rfl
  have hBridge38 : ((q11EdgeS002G027082P04AtanReduced - ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P04AtanReduced * ((q11EdgeS002G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P04AtanDown_exact : rdn q11EdgeS002G027082P04AtanRatio = q11EdgeS002G027082P04AtanDown := by
  have hBridge1 : q11EdgeS002G027082P04AtanRatio = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hInt2 : 0 < (8251261885999877860739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126086631937 : Int) * 8251261885999877860739 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354855374846764178557 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((126086631937 : Int)+1) * 8251261885999877860739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7896406511153113682181 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P04AtanRatio) = N3.frac (126086631937) 1099511627776 := root129_rdn_cert (126086631937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126086631937 : Int) * 1099511627776 = (126086631937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P04AtanRatio) = q11EdgeS002G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P04AtanUp_exact : rup q11EdgeS002G027082P04AtanRatio = q11EdgeS002G027082P04AtanUp := by
  have hBridge1 : q11EdgeS002G027082P04AtanRatio = N3.frac (946214477550000000000) (8251261885999877860739) := rfl
  have hInt2 : 0 < (8251261885999877860739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126086631938 : Int)-1) * 8251261885999877860739 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354855374846764178556 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (126086631938 : Int) * 8251261885999877860739 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7896406511153113682182 rfl
  have hBridge5 : (rup q11EdgeS002G027082P04AtanRatio) = N3.frac (126086631938) 1099511627776 := root129_rup_cert (126086631938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P04AtanUp = N3.frac (63043315969) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126086631938 : Int) * 549755813888 = (63043315969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P04AtanRatio) = q11EdgeS002G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P04AtanH0 : Rat := ((1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G027082P04AtanH1 : Rat := ((349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G027082P04AtanH2 : Rat := ((173291457158867417212479614640133015975435795851142535046439215171683451859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G027082P04AtanH3 : Rat := ((143224698099859676980472702894314703543493715081279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082P04AtanH4 : Rat := ((13155103466981972346420215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P04AtanP1 : Rat := ((15897838753216508371969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082P04AtanP2 : Rat := ((252741277023272625381522290104446666864936961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082P04AtanP3 : Rat := ((4018040068398012629092091256401578456632474102298365631635924446209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082P04AtanP4 : Rat := ((63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082P04AtanP5 : Rat := ((1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082P04AtanP6 : Rat := ((16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082P04AtanH6_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 6 0 = q11EdgeS002G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P04AtanH5_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 5 1 = q11EdgeS002G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15897838753216508371969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH6)) = q11EdgeS002G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 5 0 q11EdgeS002G027082P04AtanH6 q11EdgeS002G027082P04AtanH5 q11EdgeS002G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51106d0c61562620 : q11EdgeS002G027082P04AtanH4 = N3.frac (13155103466981972346420215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanH4_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 4 2 = q11EdgeS002G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH4 = N3.frac (13155103466981972346420215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51106d0c61562620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15897838753216508371969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15897838753216508371969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH5) = N3.frac (-15897838753216508371969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15897838753216508371969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13155103466981972346420215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH5)) = N3.frac (13155103466981972346420215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13155103466981972346420215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13155103466981972346420215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH5)) = q11EdgeS002G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 4 1 q11EdgeS002G027082P04AtanH5 q11EdgeS002G027082P04AtanH4 q11EdgeS002G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0163f97e26240f8 : q11EdgeS002G027082P04AtanH3 = N3.frac (143224698099859676980472702894314703543493715081279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanH3_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 3 3 = q11EdgeS002G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH3 = N3.frac (143224698099859676980472702894314703543493715081279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0163f97e26240f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH4 = N3.frac (13155103466981972346420215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51106d0c61562620
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15897838753216508371969 : Int) * (13155103466981972346420215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-209137713699958845956013649228187914634800953335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH4) = N3.frac (-209137713699958845956013649228187914634800953335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-209137713699958845956013649228187914634800953335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143224698099859676980472702894314703543493715081279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH4)) = N3.frac (143224698099859676980472702894314703543493715081279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143224698099859676980472702894314703543493715081279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143224698099859676980472702894314703543493715081279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH4)) = q11EdgeS002G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 3 2 q11EdgeS002G027082P04AtanH4 q11EdgeS002G027082P04AtanH3 q11EdgeS002G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1b88be2dde4a3e1 : q11EdgeS002G027082P04AtanH2 = N3.frac (173291457158867417212479614640133015975435795851142535046439215171683451859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanH2_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 2 4 = q11EdgeS002G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH2 = N3.frac (173291457158867417212479614640133015975435795851142535046439215171683451859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1b88be2dde4a3e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH3 = N3.frac (143224698099859676980472702894314703543493715081279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0163f97e26240f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15897838753216508371969 : Int) * (143224698099859676980472702894314703543493715081279 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-325280450838526283253367586683183418297021987908748361519959751257181193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH3) = N3.frac (-325280450838526283253367586683183418297021987908748361519959751257181193) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-325280450838526283253367586683183418297021987908748361519959751257181193 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173291457158867417212479614640133015975435795851142535046439215171683451859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH3)) = N3.frac (173291457158867417212479614640133015975435795851142535046439215171683451859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173291457158867417212479614640133015975435795851142535046439215171683451859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173291457158867417212479614640133015975435795851142535046439215171683451859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH3)) = q11EdgeS002G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 2 3 q11EdgeS002G027082P04AtanH3 q11EdgeS002G027082P04AtanH2 q11EdgeS002G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25c4ac8314c602ab : q11EdgeS002G027082P04AtanH1 = N3.frac (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanH1_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 1 5 = q11EdgeS002G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH1 = N3.frac (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25c4ac8314c602ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH2 = N3.frac (173291457158867417212479614640133015975435795851142535046439215171683451859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1b88be2dde4a3e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15897838753216508371969 : Int) * (173291457158867417212479614640133015975435795851142535046439215171683451859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2754959643221600754215179747541006659964386988444137885642958724546766809500159360818010276540371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH2) = N3.frac (-2754959643221600754215179747541006659964386988444137885642958724546766809500159360818010276540371) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2754959643221600754215179747541006659964386988444137885642958724546766809500159360818010276540371 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH2)) = N3.frac (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH2)) = q11EdgeS002G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 1 4 q11EdgeS002G027082P04AtanH2 q11EdgeS002G027082P04AtanH1 q11EdgeS002G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dd6cb30e701d67c2 : q11EdgeS002G027082P04AtanH0 = N3.frac (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanH0_exact : hsum (-q11EdgeS002G027082P04AtanDown ^ 2) 0 6 = q11EdgeS002G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge8 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (-15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P04AtanH0 = N3.frac (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd6cb30e701d67c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P04AtanH1 = N3.frac (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25c4ac8314c602ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15897838753216508371969 : Int) * (349682901283728562840963401770435092249481859200403569155618906566119487944305531392970734067994669 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5559202379365642670328400355811532914815771599466387102280992401372000505738723237240173721007236500229132127333761033261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH1) = N3.frac (-5559202379365642670328400355811532914815771599466387102280992401372000505738723237240173721007236500229132127333761033261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5559202379365642670328400355811532914815771599466387102280992401372000505738723237240173721007236500229132127333761033261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH1)) = N3.frac (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P04AtanDown ^ 2)) * q11EdgeS002G027082P04AtanH1)) = q11EdgeS002G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P04AtanDown ^ 2) 0 5 q11EdgeS002G027082P04AtanH1 q11EdgeS002G027082P04AtanH0 q11EdgeS002G027082P04AtanH1_exact hBridge33
theorem q11EdgeS002G027082P04AtanP0_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_846096512eba7abf : q11EdgeS002G027082P04AtanP1 = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP1_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP1 = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_846096512eba7abf
  have hBridge2 : q11EdgeS002G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP0 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15897838753216508371969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15897838753216508371969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP0 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 0 q11EdgeS002G027082P04AtanP0 q11EdgeS002G027082P04AtanP1 q11EdgeS002G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_744195c9c787fedc : q11EdgeS002G027082P04AtanP2 = N3.frac (252741277023272625381522290104446666864936961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP2_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP2 = N3.frac (252741277023272625381522290104446666864936961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_744195c9c787fedc
  have hBridge2 : q11EdgeS002G027082P04AtanP1 = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_846096512eba7abf
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15897838753216508371969 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (252741277023272625381522290104446666864936961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP1 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (252741277023272625381522290104446666864936961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252741277023272625381522290104446666864936961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (252741277023272625381522290104446666864936961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP1 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 1 q11EdgeS002G027082P04AtanP1 q11EdgeS002G027082P04AtanP2 q11EdgeS002G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_411252c3147b8bfc : q11EdgeS002G027082P04AtanP3 = N3.frac (4018040068398012629092091256401578456632474102298365631635924446209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP3_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP3 = N3.frac (4018040068398012629092091256401578456632474102298365631635924446209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_411252c3147b8bfc
  have hBridge2 : q11EdgeS002G027082P04AtanP2 = N3.frac (252741277023272625381522290104446666864936961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_744195c9c787fedc
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252741277023272625381522290104446666864936961 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4018040068398012629092091256401578456632474102298365631635924446209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP2 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (4018040068398012629092091256401578456632474102298365631635924446209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4018040068398012629092091256401578456632474102298365631635924446209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4018040068398012629092091256401578456632474102298365631635924446209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP2 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 2 q11EdgeS002G027082P04AtanP2 q11EdgeS002G027082P04AtanP3 q11EdgeS002G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efab36a7ce7d4604 : q11EdgeS002G027082P04AtanP4 = N3.frac (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP4_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP4 = N3.frac (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efab36a7ce7d4604
  have hBridge2 : q11EdgeS002G027082P04AtanP3 = N3.frac (4018040068398012629092091256401578456632474102298365631635924446209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_411252c3147b8bfc
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4018040068398012629092091256401578456632474102298365631635924446209 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP3 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP3 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 3 q11EdgeS002G027082P04AtanP3 q11EdgeS002G027082P04AtanP4 q11EdgeS002G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa3db7d5fc4cf2b5 : q11EdgeS002G027082P04AtanP5 = N3.frac (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP5_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP5 = N3.frac (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa3db7d5fc4cf2b5
  have hBridge2 : q11EdgeS002G027082P04AtanP4 = N3.frac (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efab36a7ce7d4604
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63878153111354635116678726702073303442718762162715164145250096351916500501359998503915521 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP4 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP4 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 4 q11EdgeS002G027082P04AtanP4 q11EdgeS002G027082P04AtanP5 q11EdgeS002G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80485c648f3556a1 : q11EdgeS002G027082P04AtanP6 = N3.frac (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanP6_exact : (q11EdgeS002G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P04AtanP6 = N3.frac (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80485c648f3556a1
  have hBridge2 : q11EdgeS002G027082P04AtanP5 = N3.frac (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa3db7d5fc4cf2b5
  have hBridge3 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126086631937 : Int) * (126086631937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15897838753216508371969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P04AtanDown ^ 2) = (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanDown) := pow_two q11EdgeS002G027082P04AtanDown
  have hBridge10 : (q11EdgeS002G027082P04AtanDown ^ 2) = N3.frac (15897838753216508371969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1015524578017591397418635642032230996395064432215883990292093480322238767296158741036147417538448338123620430849 : Int) * (15897838753216508371969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P04AtanP5 * (q11EdgeS002G027082P04AtanDown ^ 2)) = N3.frac (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P04AtanP5 * (q11EdgeS002G027082P04AtanDown ^ 2)) = q11EdgeS002G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P04AtanDown ^ 2) 5 q11EdgeS002G027082P04AtanP5 q11EdgeS002G027082P04AtanP6 q11EdgeS002G027082P04AtanP5_exact hBridge19
def q11EdgeS002G027082P04AtanSeries : QI := ⟨((2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Rat) / (6435 * 2 ^ 520)), ((2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G027082P04AtanShifted : QI := ⟨((2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Rat) / (6435 * 2 ^ 520)), ((2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G027082P04AtanPositive : QI := ⟨((613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Rat) / (122737884521484375 * 2 ^ 520)), ((613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G027082P04AtanValue : QI := ⟨((800785284883 : Rat) / 549755813888), ((200196321221 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_fd69892ffe21ce65 : q11EdgeS002G027082P04AtanSeries.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33255df628568e37 : q11EdgeS002G027082P04AtanSeries.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanSeries_exact : atser q11EdgeS002G027082P04AtanRatio = q11EdgeS002G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P04AtanRatio q11EdgeS002G027082P04AtanDown q11EdgeS002G027082P04AtanUp q11EdgeS002G027082P04AtanH0 q11EdgeS002G027082P04AtanP6 q11EdgeS002G027082P04AtanSeries
    q11EdgeS002G027082P04AtanDown_exact q11EdgeS002G027082P04AtanUp_exact q11EdgeS002G027082P04AtanH0_exact q11EdgeS002G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04AtanDown = N3.frac (126086631937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P04AtanUp = N3.frac (63043315969) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082P04AtanH0 = N3.frac (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd6cb30e701d67c2
  have hBridge7 : q11EdgeS002G027082P04AtanP6 = N3.frac (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80485c648f3556a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126086631937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126086631937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (126086631937 : Int) * (1272654487273654109209351589785679344878388595850999251748895389086248572392597668104434276152660990060542937999176248187859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (160464717919844676264927115979732760271184668910723187948925376470034230495357161641608289054867582676901692769886746814455140965052883 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) = N3.frac (160464717919844676264927115979732760271184668910723187948925376470034230495357161641608289054867582676901692769886746814455140965052883) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126086631937 : Int) * (16144645991251906006682504313184806081534854028068056271183837918845842962637148514296744557452740806861273317363347587044223334471681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) = N3.frac (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat)) = N3.frac (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((160464717919844676264927115979732760271184668910723187948925376470034230495357161641608289054867582676901692769886746814455140965052883 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) - ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat))) = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((160464717919844676264927115979732760271184668910723187948925376470034230495357161641608289054867582676901692769886746814455140965052883 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2035624036852141594514296383753947620663204351874038878251761230936579877472531787605340013412851680386577772985551398501842057315557686596676097 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2521869228197228117659946215579727270087126584717232708536199588747804627490235746833074198469565345787567464639956199906881448032021594594524471674561101838319 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) + ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat))) = N3.frac (2521869228197228117659946215579727270087126584717232708536199588747804627490235746833074198469565345787567464639956199906881448032021594594524471674561101838319) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63043315969 : Int) * 1099511627776 - (126086631937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G027082P04AtanUp - q11EdgeS002G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2521869228197228117659946215579727270087126584717232708536199588747804627490235746833074198469565345787567464639956199906881448032021594594524471674561101838319 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) + ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P04AtanUp - q11EdgeS002G027082P04AtanDown)) = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P04AtanSeries.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd69892ffe21ce65
  have hBridge52 : q11EdgeS002G027082P04AtanSeries.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33255df628568e37
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) - ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat))) = q11EdgeS002G027082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanH0) + ((q11EdgeS002G027082P04AtanDown * q11EdgeS002G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P04AtanUp - q11EdgeS002G027082P04AtanDown)) = q11EdgeS002G027082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_71703c9f00583b9d : q11EdgeS002G027082P04AtanShifted.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22ef0bb3e9a11a75 : q11EdgeS002G027082P04AtanShifted.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanShifted_exact : atanS q11EdgeS002G027082P04AtanReduced = q11EdgeS002G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P04AtanReduced q11EdgeS002G027082P04AtanRatio q11EdgeS002G027082P04AtanIndex q11EdgeS002G027082P04AtanSeries q11EdgeS002G027082P04AtanShifted
    q11EdgeS002G027082P04AtanIndex_exact q11EdgeS002G027082P04AtanRatio_exact q11EdgeS002G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04AtanSeries.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd69892ffe21ce65
  have hBridge5 : q11EdgeS002G027082P04AtanSeries.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33255df628568e37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P04AtanSeries.lo) = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P04AtanSeries.hi) = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P04AtanShifted.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71703c9f00583b9d
  have hBridge17 : q11EdgeS002G027082P04AtanShifted.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22ef0bb3e9a11a75
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P04AtanSeries.lo) = q11EdgeS002G027082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P04AtanSeries.hi) = q11EdgeS002G027082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f2fba09456052fd1 : q11EdgeS002G027082P04AtanPositive.lo = N3.frac (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72d1aa92cebbc1b2 : q11EdgeS002G027082P04AtanPositive.hi = N3.frac (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P04AtanPositive_exact : atanP q11EdgeS002G027082P04AtanMagnitude = q11EdgeS002G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P04AtanMagnitude q11EdgeS002G027082P04AtanReduced q11EdgeS002G027082P04AtanShifted q11EdgeS002G027082P04AtanPositive
    q11EdgeS002G027082P04AtanReduced_exact q11EdgeS002G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04AtanMagnitude = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (8251261885999877860739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305047408449877860738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P04AtanShifted.lo = N3.frac (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71703c9f00583b9d
  have hBridge24 : q11EdgeS002G027082P04AtanShifted.hi = N3.frac (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22ef0bb3e9a11a75
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2521869228217316569581229625588667848260845609894724937584248678103583302525425013972379390235039515560781035474369686208647699650353802318020691790507079120879 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P04AtanShifted.hi) = N3.frac (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2521869228195212849863462595401158116667210176572776136227844290258335383871608532754376391999836059174288741476373487911625752147504770957782069564830392502289 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P04AtanShifted.lo) = N3.frac (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P04AtanPositive.lo = N3.frac (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2fba09456052fd1
  have hBridge46 : q11EdgeS002G027082P04AtanPositive.hi = N3.frac (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72d1aa92cebbc1b2
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P04AtanShifted.hi) = q11EdgeS002G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P04AtanShifted.lo) = q11EdgeS002G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P04AtanValue_exact : atanI q11EdgeS002G027082P04AtanArgument = q11EdgeS002G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P04AtanArgument q11EdgeS002G027082P04AtanMagnitude q11EdgeS002G027082P04AtanPositive q11EdgeS002G027082P04AtanValue
    q11EdgeS002G027082P04AtanMagnitude_exact q11EdgeS002G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04AtanArgument = N3.frac (8251261885999877860739) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (8251261885999877860739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251261885999877860739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P04AtanPositive.lo = N3.frac (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2fba09456052fd1
  have hBridge10 : q11EdgeS002G027082P04AtanPositive.hi = N3.frac (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72d1aa92cebbc1b2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1601570569766 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279657770200575694709210992746992995371088155828888536840962922424974760676073570095718842347532004323274767168211300315905149997121876013503276950832866148587535535676850176 rfl
  have hInt13 : (613652675424577779228659352275862572767820222456119438336365976777773118517700745999610247395401802569251657613085774720825389319138019563156802601211907203826455884471749901 : Int) * 1099511627776 < ((1601570569766 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141627601035657763961486521234719015519193675496853901565536676648997658921208045117758018534811860702044349079005680822981110920333574072460104549919825051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P04AtanPositive.lo) = N3.frac (1601570569766) 1099511627776 := root129_rdn_cert (1601570569766 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1601570569768 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 321921001415928686387315062946703570857465512071127922720663637078156722052340178961457926783881157929095896691735316466103964040965512071131507885474315363696921888300204031 rfl
  have hInt17 : (613652675424999374226603315565979091081865303831759748904969996481376926814427924804344485527842622273784547402993942530315959423972756952986644638558215494802499293440357107 : Int) * 1099511627776 ≤ (1601570569768 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99364369820304772283382451035008440032816319254614515685835961995815697544941436252018934098462707096223219555481664672782296876489938014831873615278375836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G027082P04AtanPositive.hi) = N3.frac (1601570569768) 1099511627776 := root129_rup_cert (1601570569768 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P04AtanValue.lo = N3.frac (800785284883) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G027082P04AtanValue.hi = N3.frac (200196321221) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601570569766 : Int) * 549755813888 = (800785284883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P04AtanPositive.lo) = q11EdgeS002G027082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601570569768 : Int) * 137438953472 = (200196321221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P04AtanPositive.hi) = q11EdgeS002G027082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P04 : EV := ⟨⟨((-299436210487 : Rat) / 549755813888), ((-299436209691 : Rat) / 549755813888)⟩, ⟨((550475559301 : Rat) / 1099511627776), ((1100951120543 : Rat) / 2199023255552)⟩, ⟨((800785284883 : Rat) / 549755813888), ((200196321221 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G027082P04AtU_exact : edge q11EdgeS002G027082P04U q11EdgeS002G027082Y = q11EdgeS002G027082P04 := by
  refine q11Edge082_exact q11EdgeS002G027082P04U q11EdgeS002G027082Y q11EdgeS002G027082P04LogArgument q11EdgeS002G027082P04AtanArgument q11EdgeS002G027082P04LogValue q11EdgeS002G027082P04AtanValue q11EdgeS002G027082P04
    q11EdgeS002G027082P04LogArgument_exact q11EdgeS002G027082P04AtanArgument_exact q11EdgeS002G027082P04LogValue_exact q11EdgeS002G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P04U = N3.frac (8251261885999877860739) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (8251261885999877860739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251261885999877860739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P04LogValue.lo = N3.frac (550475559301) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G027082P04LogValue.hi = N3.frac (1100951120543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (550475559301 : Int) * (1099511627776 : Int) = (550475559301 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) = N3.frac (550475559301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1100951120543 : Int) * (2199023255552 : Int) = (1100951120543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) = N3.frac (1100951120543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P04AtanValue.lo = N3.frac (800785284883) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G027082P04AtanValue.hi = N3.frac (200196321221) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((550475559301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-549036068475 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-549036068475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (221404076888638726860772160307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8251261885999877860739 : Int) * (-549036068475 : Int) * (221404076888638726860772160307200 : Int) = (-181209615433879463399613364724121 : Int) * 5034145872028573805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (-181209615433879463399613364724121) (221404076888638726860772160307200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (800785284883 : Int) * (4324298376731225133999456256 : Int) = (1183929109320774621682265625 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.lo) = N3.frac (1183929109320774621682265625) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (221404076888638726860772160307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (221404076888638726860772160307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-181209615433879463399613364724121 : Int) * 4324298376731225133999456256 + (1183929109320774621682265625 : Int) * 221404076888638726860772160307200) * (221404076888638726860772160307200 : Int) = (-120592445036655802769481364724121 : Int) * 221404076888638726860772160307200 * 4324298376731225133999456256 := rfl
  have hBridge57 : ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.lo)) = N3.frac (-120592445036655802769481364724121) (221404076888638726860772160307200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1100951120543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098072135009 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1098072135009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8251261885999877860739 : Int) * (-1098072135009 : Int) * (11070203844431936343038608015360000 : Int) = (-9060480755678273849254905308511651 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9060480755678273849254905308511651) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081074594182806283499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (200196321221 : Int) * (1081074594182806283499864064 : Int) = (295982277330563270450859375 : Int) * 1006829174405714761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.hi) = N3.frac (295982277330563270450859375) (1081074594182806283499864064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081074594182806283499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9060480755678273849254905308511651 : Int) * 1081074594182806283499864064 + (295982277330563270450859375 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (-6029622235813305959838105308511651 : Int) * 11070203844431936343038608015360000 * 1081074594182806283499864064 := rfl
  have hBridge77 : ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.hi)) = N3.frac (-6029622235813305959838105308511651) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (221404076888638726860772160307200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-598872420974 : Int) * 221404076888638726860772160307200 ≤ (-120592445036655802769481364724121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71482059855282451076665682427904 rfl
  have hInt80 : (-120592445036655802769481364724121 : Int) * 1099511627776 < ((-598872420974 : Int)+1) * 221404076888638726860772160307200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149922017033356275784106477879295 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.lo))) = N3.frac (-598872420974) 1099511627776 := root129_rdn_cert (-598872420974 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-598872419382 : Int)-1) * 11070203844431936343038608015360000 < (-6029622235813305959838105308511651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4488911885459362741867166851661823 rfl
  have hInt84 : (-6029622235813305959838105308511651 : Int) * 1099511627776 ≤ (-598872419382 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6581291958972573601171441163698176 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.hi))) = N3.frac (-598872419382) 1099511627776 := root129_rup_cert (-598872419382 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P04.g.lo = N3.frac (-299436210487) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-598872420974 : Int) * 549755813888 = (-299436210487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.lo))) = q11EdgeS002G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P04.g.hi = N3.frac (-299436209691) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-598872419382 : Int) * 549755813888 = (-299436209691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P04AtanValue.hi))) = q11EdgeS002G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P04.l.lo = N3.frac (550475559301) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (550475559301 : Int) * 1099511627776 = (550475559301 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.lo) = q11EdgeS002G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P04.l.hi = N3.frac (1100951120543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1100951120543 : Int) * 2199023255552 = (1100951120543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P04LogValue.hi) = q11EdgeS002G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P04.a.lo = N3.frac (800785284883) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800785284883 : Int) * 549755813888 = (800785284883 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G027082P04AtanValue.lo = q11EdgeS002G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P04.a.hi = N3.frac (200196321221) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (200196321221 : Int) * 137438953472 = (200196321221 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G027082P04AtanValue.hi = q11EdgeS002G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P04_exact : edge (q11EdgeS002G027082X - pinnedEdge 4) q11EdgeS002G027082Y = q11EdgeS002G027082P04 := by
  rw [q11EdgeS002G027082P04U_exact]
  exact q11EdgeS002G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
