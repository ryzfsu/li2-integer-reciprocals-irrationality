/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082P05U : Rat := ((3823333179723707339773 : Rat) / 2505039816890648322500)
def q11EdgeS001G018082P05LogArgument : Rat := ((14683949862566816779659251770375312467691529 : Rat) / 6275224484207532876625471754372064006250000)
def q11EdgeS001G018082P05AtanArgument : Rat := ((3823333179723707339773 : Rat) / 257047192925000000000)
theorem q11EdgeS001G018082P05U_exact : q11EdgeS001G018082X - pinnedEdge 5 = q11EdgeS001G018082P05U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (28 : Int) * 5010079633781296645000) * (2505039816890648322500 : Int) = (3823333179723707339773 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 5) = N3.frac (3823333179723707339773) (2505039816890648322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P05U = N3.frac (3823333179723707339773) (2505039816890648322500) := rfl
  have hInt9 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3823333179723707339773 : Int) * 2505039816890648322500 = (3823333179723707339773 : Int) * 2505039816890648322500 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 5) = q11EdgeS001G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P05LogArgument_exact : q11EdgeS001G018082P05U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P05LogArgument := by
  have hBridge1 : q11EdgeS001G018082P05U = N3.frac (3823333179723707339773) (2505039816890648322500) := rfl
  have hInt2 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3823333179723707339773 : Int) * (3823333179723707339773 : Int) * (6275224484207532876625471754372064006250000 : Int) = (14617876603176194609603626770375312467691529 : Int) * 2505039816890648322500 * 2505039816890648322500 := rfl
  have hBridge6 : (q11EdgeS001G018082P05U * q11EdgeS001G018082P05U) = N3.frac (14617876603176194609603626770375312467691529) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05U ^ 2) = (q11EdgeS001G018082P05U * q11EdgeS001G018082P05U) := pow_two q11EdgeS001G018082P05U
  have hBridge8 : (q11EdgeS001G018082P05U ^ 2) = N3.frac (14617876603176194609603626770375312467691529) (6275224484207532876625471754372064006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14617876603176194609603626770375312467691529 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 6275224484207532876625471754372064006250000) * (6275224484207532876625471754372064006250000 : Int) = (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P05U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P05LogArgument = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := rfl
  have hInt23 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 = (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P05U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P05AtanArgument_exact : q11EdgeS001G018082P05U / q11EdgeS001G018082Y = q11EdgeS001G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P05U = N3.frac (3823333179723707339773) (2505039816890648322500) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3823333179723707339773 : Int) * 1002015926756259329 * (257047192925000000000 : Int) = (3823333179723707339773 : Int) * 2505039816890648322500 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P05U / q11EdgeS001G018082Y) = N3.frac (3823333179723707339773) (257047192925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P05AtanArgument = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hInt10 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3823333179723707339773 : Int) * 257047192925000000000 = (3823333179723707339773 : Int) * 257047192925000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P05U / q11EdgeS001G018082Y) = q11EdgeS001G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P05LogK : Int := 1
def q11EdgeS001G018082P05LogDown : Rat := ((1286421996233 : Rat) / 1099511627776)
def q11EdgeS001G018082P05LogUp : Rat := ((643210998117 : Rat) / 549755813888)
def q11EdgeS001G018082P05LogY : Rat := ((186910368457 : Rat) / 2385933624009)
theorem q11EdgeS001G018082P05LogK_exact : logRed q11EdgeS001G018082P05LogArgument = q11EdgeS001G018082P05LogK := by
  have hBridge1 : q11EdgeS001G018082P05LogArgument = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := rfl
  have hInt2 : (6275224484207532876625471754372064006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1866436812739732766763994948879652654130569 : Int) * 14683949862566816779659251770375312467691529 + (-4367439706562194625113350221088463486943037 : Int) * 6275224484207532876625471754372064006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P05LogArgument.num = (14683949862566816779659251770375312467691529 : Int) ∧ q11EdgeS001G018082P05LogArgument.den = (6275224484207532876625471754372064006250000 : Nat) := N3.canonical hInt2 (1866436812739732766763994948879652654130569) (-4367439706562194625113350221088463486943037) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14683949862566816779659251770375312467691529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14683949862566816779659251770375312467691529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14683949862566816779659251770375312467691529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6275224484207532876625471754372064006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6275224484207532876625471754372064006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6275224484207532876625471754372064006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12550448968415065753250943508744128012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14683949862566816779659251770375312467691529 : Int) * 1 * (12550448968415065753250943508744128012500000 : Int) = (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P05LogArgument / pow2z (1 : Int)) = N3.frac (14683949862566816779659251770375312467691529) (12550448968415065753250943508744128012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12550448968415065753250943508744128012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12550448968415065753250943508744128012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14683949862566816779659251770375312467691529 : Int) * 3 ≤ (4 : Int) * 12550448968415065753250943508744128012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6149946285959812674026018723850574646925413 rfl
  have hBridge42 : (q11EdgeS001G018082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12550448968415065753250943508744128012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12550448968415065753250943508744128012499999 rfl
  have hInt45 : (2 : Int) * 12550448968415065753250943508744128012500000 ≤ (14683949862566816779659251770375312467691529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18950951650870318832475868293637681378074587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14683949862566816779659251770375312467691529 : Int) - (Nat.log2 6275224484207532876625471754372064006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G018082P05LogDown_exact : rdn (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK) = q11EdgeS001G018082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogArgument = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := rfl
  have hInt10 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12550448968415065753250943508744128012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14683949862566816779659251770375312467691529 : Int) * 1 * (12550448968415065753250943508744128012500000 : Int) = (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK) = N3.frac (14683949862566816779659251770375312467691529) (12550448968415065753250943508744128012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12550448968415065753250943508744128012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286421996233 : Int) * 12550448968415065753250943508744128012500000 ≤ (14683949862566816779659251770375312467691529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3107754556861682754235137138995682923809504 rfl
  have hInt18 : (14683949862566816779659251770375312467691529 : Int) * 1099511627776 < ((1286421996233 : Int)+1) * 12550448968415065753250943508744128012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9442694411553382999015806369748445088690495 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK)) = N3.frac (1286421996233) 1099511627776 := root129_rdn_cert (1286421996233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P05LogDown = N3.frac (1286421996233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286421996233 : Int) * 1099511627776 = (1286421996233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK)) = q11EdgeS001G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P05LogUp_exact : rup (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK) = q11EdgeS001G018082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogArgument = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := rfl
  have hInt10 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12550448968415065753250943508744128012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14683949862566816779659251770375312467691529 : Int) * 1 * (12550448968415065753250943508744128012500000 : Int) = (14683949862566816779659251770375312467691529 : Int) * 6275224484207532876625471754372064006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK) = N3.frac (14683949862566816779659251770375312467691529) (12550448968415065753250943508744128012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12550448968415065753250943508744128012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286421996234 : Int)-1) * 12550448968415065753250943508744128012500000 < (14683949862566816779659251770375312467691529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3107754556861682754235137138995682923809503 rfl
  have hInt18 : (14683949862566816779659251770375312467691529 : Int) * 1099511627776 ≤ (1286421996234 : Int) * 12550448968415065753250943508744128012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9442694411553382999015806369748445088690496 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK)) = N3.frac (1286421996234) 1099511627776 := root129_rup_cert (1286421996234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P05LogUp = N3.frac (643210998117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286421996234 : Int) * 549755813888 = (643210998117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P05LogArgument / pow2z q11EdgeS001G018082P05LogK)) = q11EdgeS001G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P05LogY_exact : logCoordinate q11EdgeS001G018082P05LogDown = q11EdgeS001G018082P05LogY := by
  have hBridge1 : q11EdgeS001G018082P05LogDown = N3.frac (1286421996233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1286421996233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186910368457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P05LogDown - (1 : Rat)) = N3.frac (186910368457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1286421996233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385933624009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P05LogDown + (1 : Rat)) = N3.frac (2385933624009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186910368457 : Int) * 1099511627776 * (2385933624009 : Int) = (186910368457 : Int) * 1099511627776 * (2385933624009 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P05LogDown - (1 : Rat)) / (q11EdgeS001G018082P05LogDown + (1 : Rat))) = N3.frac (186910368457) (2385933624009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P05LogDown = ((q11EdgeS001G018082P05LogDown - (1 : Rat)) / (q11EdgeS001G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P05LogDown = N3.frac (186910368457) (2385933624009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt23 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186910368457 : Int) * 2385933624009 = (186910368457 : Int) * 2385933624009 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P05LogDown = q11EdgeS001G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P05LogH0 : Rat := ((2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572 : Rat) / 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385)
def q11EdgeS001G018082P05LogH1 : Rat := ((135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363 : Rat) / 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585)
def q11EdgeS001G018082P05LogH2 : Rat := ((14267554395378649470380770281659183509251167793998671038008060224052261736032 : Rat) / 71024939888557619305838278237345506807741070350225306328132903374272465164785)
def q11EdgeS001G018082P05LogH3 : Rat := ((358182610996310721573695144490086766071756604874135 : Rat) / 2495307979508609895196564444231900157635453136473197)
def q11EdgeS001G018082P05LogH4 : Rat := ((6992654579163833944288948 : Rat) / 62619471839943921993552891)
def q11EdgeS001G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P05LogP1 : Rat := ((34935485836731500560849 : Rat) / 5692679258176720181232081)
def q11EdgeS001G018082P05LogP2 : Rat := ((1220488170648467273861667684340050401551600801 : Rat) / 32406597136475453184370966808206495553707183590561)
def q11EdgeS001G018082P05LogP3 : Rat := ((42638347199587867162442748240452781800069268169629678281745257640049 : Rat) / 184480363346902907287891631785313004695431351559026769683462086686421987441)
def q11EdgeS001G018082P05LogP4 : Rat := ((1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601 : Rat) / 1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721)
def q11EdgeS001G018082P05LogP5 : Rat := ((52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249 : Rat) / 5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401)
def q11EdgeS001G018082P05LogP6 : Rat := ((1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401 : Rat) / 34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481)
theorem q11EdgeS001G018082P05LogH6_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 6 0 = q11EdgeS001G018082P05LogH6 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P05LogH5_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 5 1 = q11EdgeS001G018082P05LogH5 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5692679258176720181232081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH6)) = q11EdgeS001G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 5 0 q11EdgeS001G018082P05LogH6 q11EdgeS001G018082P05LogH5 q11EdgeS001G018082P05LogH6_exact hBridge32
theorem q11EdgeS001G018082P05LogH4_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 4 2 = q11EdgeS001G018082P05LogH4 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH4 = N3.frac (6992654579163833944288948) (62619471839943921993552891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (1 : Int) * (62619471839943921993552891 : Int) = (34935485836731500560849 : Int) * 5692679258176720181232081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH5) = N3.frac (34935485836731500560849) (62619471839943921993552891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62619471839943921993552891 + (34935485836731500560849 : Int) * 9) * (62619471839943921993552891 : Int) = (6992654579163833944288948 : Int) * 9 * 62619471839943921993552891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH5)) = N3.frac (6992654579163833944288948) (62619471839943921993552891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6992654579163833944288948 : Int) * 62619471839943921993552891 = (6992654579163833944288948 : Int) * 62619471839943921993552891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH5)) = q11EdgeS001G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 4 1 q11EdgeS001G018082P05LogH5 q11EdgeS001G018082P05LogH4 q11EdgeS001G018082P05LogH5_exact hBridge32
theorem q11EdgeS001G018082P05LogH3_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 3 3 = q11EdgeS001G018082P05LogH3 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH3 = N3.frac (358182610996310721573695144490086766071756604874135) (2495307979508609895196564444231900157635453136473197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH4 = N3.frac (6992654579163833944288948) (62619471839943921993552891) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62619471839943921993552891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356472568501229985028080634890271451090779019496171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (6992654579163833944288948 : Int) * (356472568501229985028080634890271451090779019496171 : Int) = (244291785011533792230644228545044997282512196852 : Int) * 5692679258176720181232081 * 62619471839943921993552891 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH4) = N3.frac (244291785011533792230644228545044997282512196852) (356472568501229985028080634890271451090779019496171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356472568501229985028080634890271451090779019496171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2495307979508609895196564444231900157635453136473197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356472568501229985028080634890271451090779019496171 + (244291785011533792230644228545044997282512196852 : Int) * 7) * (2495307979508609895196564444231900157635453136473197 : Int) = (358182610996310721573695144490086766071756604874135 : Int) * 7 * 356472568501229985028080634890271451090779019496171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH4)) = N3.frac (358182610996310721573695144490086766071756604874135) (2495307979508609895196564444231900157635453136473197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2495307979508609895196564444231900157635453136473197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2495307979508609895196564444231900157635453136473197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358182610996310721573695144490086766071756604874135 : Int) * 2495307979508609895196564444231900157635453136473197 = (358182610996310721573695144490086766071756604874135 : Int) * 2495307979508609895196564444231900157635453136473197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH4)) = q11EdgeS001G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 3 2 q11EdgeS001G018082P05LogH4 q11EdgeS001G018082P05LogH3 q11EdgeS001G018082P05LogH4_exact hBridge32
theorem q11EdgeS001G018082P05LogH2_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 2 4 = q11EdgeS001G018082P05LogH2 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH2 = N3.frac (14267554395378649470380770281659183509251167793998671038008060224052261736032) (71024939888557619305838278237345506807741070350225306328132903374272465164785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH3 = N3.frac (358182610996310721573695144490086766071756604874135) (2495307979508609895196564444231900157635453136473197) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2495307979508609895196564444231900157635453136473197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14204987977711523861167655647469101361548214070045061265626580674854493032957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (358182610996310721573695144490086766071756604874135 : Int) * (14204987977711523861167655647469101361548214070045061265626580674854493032957 : Int) = (12513283533425121842622926838016429540590744790721954476295909839553740615 : Int) * 5692679258176720181232081 * 2495307979508609895196564444231900157635453136473197 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH3) = N3.frac (12513283533425121842622926838016429540590744790721954476295909839553740615) (14204987977711523861167655647469101361548214070045061265626580674854493032957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14204987977711523861167655647469101361548214070045061265626580674854493032957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71024939888557619305838278237345506807741070350225306328132903374272465164785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14204987977711523861167655647469101361548214070045061265626580674854493032957 + (12513283533425121842622926838016429540590744790721954476295909839553740615 : Int) * 5) * (71024939888557619305838278237345506807741070350225306328132903374272465164785 : Int) = (14267554395378649470380770281659183509251167793998671038008060224052261736032 : Int) * 5 * 14204987977711523861167655647469101361548214070045061265626580674854493032957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH3)) = N3.frac (14267554395378649470380770281659183509251167793998671038008060224052261736032) (71024939888557619305838278237345506807741070350225306328132903374272465164785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71024939888557619305838278237345506807741070350225306328132903374272465164785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71024939888557619305838278237345506807741070350225306328132903374272465164785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14267554395378649470380770281659183509251167793998671038008060224052261736032 : Int) * 71024939888557619305838278237345506807741070350225306328132903374272465164785 = (14267554395378649470380770281659183509251167793998671038008060224052261736032 : Int) * 71024939888557619305838278237345506807741070350225306328132903374272465164785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH3)) = q11EdgeS001G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 2 3 q11EdgeS001G018082P05LogH3 q11EdgeS001G018082P05LogH2 q11EdgeS001G018082P05LogH3_exact hBridge32
theorem q11EdgeS001G018082P05LogH1_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 1 5 = q11EdgeS001G018082P05LogH1 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH1 = N3.frac (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363) (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH2 = N3.frac (14267554395378649470380770281659183509251167793998671038008060224052261736032) (71024939888557619305838278237345506807741070350225306328132903374272465164785) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71024939888557619305838278237345506807741070350225306328132903374272465164785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (14267554395378649470380770281659183509251167793998671038008060224052261736032 : Int) * (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) = (498443944504547076471459398882977846341387271868988579072472239571876325452587504902146350391811168 : Int) * 5692679258176720181232081 * 71024939888557619305838278237345506807741070350225306328132903374272465164785 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH2) = N3.frac (498443944504547076471459398882977846341387271868988579072472239571876325452587504902146350391811168) (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 + (498443944504547076471459398882977846341387271868988579072472239571876325452587504902146350391811168 : Int) * 3) * (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) = (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363 : Int) * 3 * 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH2)) = N3.frac (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363) (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363 : Int) * 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 = (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363 : Int) * 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH2)) = q11EdgeS001G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 1 4 q11EdgeS001G018082P05LogH2 q11EdgeS001G018082P05LogH1 q11EdgeS001G018082P05LogH2_exact hBridge32
theorem q11EdgeS001G018082P05LogH0_exact : hsum (q11EdgeS001G018082P05LogY ^ 2) 0 6 = q11EdgeS001G018082P05LogH0 := by
  have hBridge1 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt2 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge6 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge8 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P05LogH0 = N3.frac (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572) (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P05LogH1 = N3.frac (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363) (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585) := rfl
  have hInt19 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34935485836731500560849 : Int) * (135272511316784657479574621469250558951966619735751826472316214165931144551584412393159322355056300363 : Int) * (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) = (4725810903206632028335471324097731610168216508404226316522962119348205490067600841507400857703589694907884625694505502288187 : Int) * 5692679258176720181232081 * 404322202116840331209309486211102743316875697391648513679731225779077804678395474664771528013993467585 := rfl
  have hBridge23 : ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH1) = N3.frac (4725810903206632028335471324097731610168216508404226316522962119348205490067600841507400857703589694907884625694505502288187) (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 + (4725810903206632028335471324097731610168216508404226316522962119348205490067600841507400857703589694907884625694505502288187 : Int) * 1) * (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) = (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572 : Int) * 1 * 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH1)) = N3.frac (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572) (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572 : Int) * 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 = (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572 : Int) * 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P05LogY ^ 2) * q11EdgeS001G018082P05LogH1)) = q11EdgeS001G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 0 5 q11EdgeS001G018082P05LogH1 q11EdgeS001G018082P05LogH0 q11EdgeS001G018082P05LogH1_exact hBridge32
theorem q11EdgeS001G018082P05LogP0_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P05LogP0 := by
  have hBridge1 : q11EdgeS001G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P05LogP1_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P05LogP1 := by
  have hBridge1 : q11EdgeS001G018082P05LogP1 = N3.frac (34935485836731500560849) (5692679258176720181232081) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34935485836731500560849 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 1 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP0 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34935485836731500560849 : Int) * 5692679258176720181232081 = (34935485836731500560849 : Int) * 5692679258176720181232081 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP0 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 0 q11EdgeS001G018082P05LogP0 q11EdgeS001G018082P05LogP1 q11EdgeS001G018082P05LogP0_exact hBridge19
theorem q11EdgeS001G018082P05LogP2_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P05LogP2 := by
  have hBridge1 : q11EdgeS001G018082P05LogP2 = N3.frac (1220488170648467273861667684340050401551600801) (32406597136475453184370966808206495553707183590561) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP1 = N3.frac (34935485836731500560849) (5692679258176720181232081) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32406597136475453184370966808206495553707183590561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34935485836731500560849 : Int) * (34935485836731500560849 : Int) * (32406597136475453184370966808206495553707183590561 : Int) = (1220488170648467273861667684340050401551600801 : Int) * 5692679258176720181232081 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP1 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (1220488170648467273861667684340050401551600801) (32406597136475453184370966808206495553707183590561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32406597136475453184370966808206495553707183590561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32406597136475453184370966808206495553707183590561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1220488170648467273861667684340050401551600801 : Int) * 32406597136475453184370966808206495553707183590561 = (1220488170648467273861667684340050401551600801 : Int) * 32406597136475453184370966808206495553707183590561 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP1 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 1 q11EdgeS001G018082P05LogP1 q11EdgeS001G018082P05LogP2 q11EdgeS001G018082P05LogP1_exact hBridge19
theorem q11EdgeS001G018082P05LogP3_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P05LogP3 := by
  have hBridge1 : q11EdgeS001G018082P05LogP3 = N3.frac (42638347199587867162442748240452781800069268169629678281745257640049) (184480363346902907287891631785313004695431351559026769683462086686421987441) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP2 = N3.frac (1220488170648467273861667684340050401551600801) (32406597136475453184370966808206495553707183590561) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (32406597136475453184370966808206495553707183590561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184480363346902907287891631785313004695431351559026769683462086686421987441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220488170648467273861667684340050401551600801 : Int) * (34935485836731500560849 : Int) * (184480363346902907287891631785313004695431351559026769683462086686421987441 : Int) = (42638347199587867162442748240452781800069268169629678281745257640049 : Int) * 32406597136475453184370966808206495553707183590561 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP2 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (42638347199587867162442748240452781800069268169629678281745257640049) (184480363346902907287891631785313004695431351559026769683462086686421987441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184480363346902907287891631785313004695431351559026769683462086686421987441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184480363346902907287891631785313004695431351559026769683462086686421987441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42638347199587867162442748240452781800069268169629678281745257640049 : Int) * 184480363346902907287891631785313004695431351559026769683462086686421987441 = (42638347199587867162442748240452781800069268169629678281745257640049 : Int) * 184480363346902907287891631785313004695431351559026769683462086686421987441 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP2 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 2 q11EdgeS001G018082P05LogP2 q11EdgeS001G018082P05LogP3 q11EdgeS001G018082P05LogP2_exact hBridge19
theorem q11EdgeS001G018082P05LogP4_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P05LogP4 := by
  have hBridge1 : q11EdgeS001G018082P05LogP4 = N3.frac (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601) (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP3 = N3.frac (42638347199587867162442748240452781800069268169629678281745257640049) (184480363346902907287891631785313004695431351559026769683462086686421987441) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (184480363346902907287891631785313004695431351559026769683462086686421987441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42638347199587867162442748240452781800069268169629678281745257640049 : Int) * (34935485836731500560849 : Int) * (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 : Int) = (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601 : Int) * 184480363346902907287891631785313004695431351559026769683462086686421987441 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP3 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601) (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601 : Int) * 1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 = (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601 : Int) * 1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP3 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 3 q11EdgeS001G018082P05LogP3 q11EdgeS001G018082P05LogP4 q11EdgeS001G018082P05LogP3_exact hBridge19
theorem q11EdgeS001G018082P05LogP5_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P05LogP5 := by
  have hBridge1 : q11EdgeS001G018082P05LogP5 = N3.frac (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249) (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP4 = N3.frac (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601) (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1489591374692842173181141055686234661329862619755436160430281358975834716448205845663841601 : Int) * (34935485836731500560849 : Int) * (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 : Int) = (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249 : Int) * 1050187537965819042102102561587279852771105707510775360207094092932669622541286947181224748088294721 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP4 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249) (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249 : Int) * 5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 = (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249 : Int) * 5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP4 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 4 q11EdgeS001G018082P05LogP4 q11EdgeS001G018082P05LogP5 q11EdgeS001G018082P05LogP4_exact hBridge19
theorem q11EdgeS001G018082P05LogP6_exact : (q11EdgeS001G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P05LogP6 := by
  have hBridge1 : q11EdgeS001G018082P05LogP6 = N3.frac (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401) (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481) := rfl
  have hBridge2 : q11EdgeS001G018082P05LogP5 = N3.frac (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249) (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401) := rfl
  have hBridge3 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hInt4 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge8 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge10 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge9.trans hBridge8
  have hInt11 : (5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52039598373099193517776859368032382939765933071623711845257540060566471158007064544121327730445963901851398079249 : Int) * (34935485836731500560849 : Int) * (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 : Int) = (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401 : Int) * 5978380814573694905993060457468751008785733090347106352260811392103078872766788253535304498426318404100205685837544028144401 * 5692679258176720181232081 := rfl
  have hBridge15 : (q11EdgeS001G018082P05LogP5 * (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401) (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401 : Int) * 34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 = (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401 : Int) * 34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 := rfl
  have hBridge19 : (q11EdgeS001G018082P05LogP5 * (q11EdgeS001G018082P05LogY ^ 2)) = q11EdgeS001G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05LogY ^ 2) 5 q11EdgeS001G018082P05LogP5 q11EdgeS001G018082P05LogP6 q11EdgeS001G018082P05LogP5_exact hBridge19
def q11EdgeS001G018082P05LogPositive : QI := ⟨((467372592051 : Rat) / 549755813888), ((116843148013 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082P05LogPositive_exact : logPos q11EdgeS001G018082P05LogArgument q11EdgeS001G018082P05LogK = q11EdgeS001G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P05LogArgument q11EdgeS001G018082P05LogK q11EdgeS001G018082P05LogDown q11EdgeS001G018082P05LogUp q11EdgeS001G018082P05LogY q11EdgeS001G018082P05LogH0 q11EdgeS001G018082P05LogP6 q11EdgeS001G018082P05LogPositive
    q11EdgeS001G018082P05LogDown_exact q11EdgeS001G018082P05LogUp_exact q11EdgeS001G018082P05LogY_exact q11EdgeS001G018082P05LogH0_exact q11EdgeS001G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05LogDown = N3.frac (1286421996233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P05LogUp = N3.frac (643210998117) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P05LogY = N3.frac (186910368457) (2385933624009) := rfl
  have hBridge7 : q11EdgeS001G018082P05LogH0 = N3.frac (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572) (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385) := rfl
  have hBridge8 : q11EdgeS001G018082P05LogP6 = N3.frac (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401) (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1286421996233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286421996232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385933624009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385933624008 rfl
  have hInt15 : (0 : Int) * 2385933624009 ≤ (186910368457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186910368457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186910368457 : Int) * (2306402424514079170835663747449566869992675456292040171936935348079033571505281078452599632751836175273487073673148956337882572 : Int) * (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) = (431090526976044667004962959631955937695391186426765827532978217276839712006524742494925720767148584363669101683474975816558636919718831404 : Int) * 2385933624009 * 2301676613610872538807328276125469138382507239783635945620412385959685366015213477611092231894132585578579189047454450835594385 := rfl
  have hBridge21 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0) = N3.frac (431090526976044667004962959631955937695391186426765827532978217276839712006524742494925720767148584363669101683474975816558636919718831404) (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (431090526976044667004962959631955937695391186426765827532978217276839712006524742494925720767148584363669101683474975816558636919718831404 : Int) * (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) = (862181053952089334009925919263911875390782372853531655065956434553679424013049484989851441534297168727338203366949951633117273839437662808 : Int) * 1 * 5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) = N3.frac (862181053952089334009925919263911875390782372853531655065956434553679424013049484989851441534297168727338203366949951633117273839437662808) (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81200489668606507802057112625438022684159894698684903379909926097013714699758803325460236555721616631352602592108851203862897527246191308036298332443647600700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186910368457 : Int) * (1818028651912602513959595252673022583260870283801066878118416757060015590532208780449815392203637891597220570661493751101589404848722401 : Int) * (81200489668606507802057112625438022684159894698684903379909926097013714699758803325460236555721616631352602592108851203862897527246191308036298332443647600700329 : Int) = (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 2385933624009 * 34033004460605317644792814557625299367146714473889564896648994126813929234695875999921770527729618305845643268136549139159819554558468694452361728481 := rfl
  have hBridge31 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) = N3.frac (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257) (81200489668606507802057112625438022684159894698684903379909926097013714699758803325460236555721616631352602592108851203862897527246191308036298332443647600700329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385933624009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186910368457 : Int) * (186910368457 : Int) * (5692679258176720181232081 : Int) = (34935485836731500560849 : Int) * 2385933624009 * 2385933624009 := rfl
  have hBridge36 : (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) = N3.frac (34935485836731500560849) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G018082P05LogY ^ 2) = (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogY) := pow_two q11EdgeS001G018082P05LogY
  have hBridge38 : (q11EdgeS001G018082P05LogY ^ 2) = N3.frac (34935485836731500560849) (5692679258176720181232081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5692679258176720181232081 - (34935485836731500560849 : Int) * 1) * (5692679258176720181232081 : Int) = (5657743772339988680671232 : Int) * 1 * 5692679258176720181232081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2)) = N3.frac (5657743772339988680671232) (5692679258176720181232081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81200489668606507802057112625438022684159894698684903379909926097013714699758803325460236555721616631352602592108851203862897527246191308036298332443647600700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5692679258176720181232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80702169206817159980593934557445582007261336518400388721904904835388166082587360062178163880319355815858895574568532326713346921776096255210778406466351727116288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5657743772339988680671232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 5692679258176720181232081 * (80702169206817159980593934557445582007261336518400388721904904835388166082587360062178163880319355815858895574568532326713346921776096255210778406466351727116288 : Int) = (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 81200489668606507802057112625438022684159894698684903379909926097013714699758803325460236555721616631352602592108851203862897527246191308036298332443647600700329 * (5657743772339988680671232 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))) = N3.frac (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257) (80702169206817159980593934557445582007261336518400388721904904835388166082587360062178163880319355815858895574568532326713346921776096255210778406466351727116288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80702169206817159980593934557445582007261336518400388721904904835388166082587360062178163880319355815858895574568532326713346921776096255210778406466351727116288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * (40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 : Int) = (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 1 * 80702169206817159980593934557445582007261336518400388721904904835388166082587360062178163880319355815858895574568532326713346921776096255210778406466351727116288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2)))) = N3.frac (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257) (40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G018082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G018082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G018082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643210998117 : Int) * 1099511627776 - (1286421996233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286421996233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1286421996233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1286421996233 : Int) = (1 : Int) * 1099511627776 * (1286421996233 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) / q11EdgeS001G018082P05LogDown) = N3.frac (1) (1286421996233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((862181053952089334009925919263911875390782372853531655065956434553679424013049484989851441534297168727338203366949951633117273839437662808 : Int) * 40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 - (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465) * (470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680 : Int) = (73909083161010599430957418818399204342557637423591693437376291542285367828470885258816115839118348862943224560352034926063840350332633212427085228401615720437751 : Int) * 5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 * 40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) = N3.frac (73909083161010599430957418818399204342557637423591693437376291542285367828470885258816115839118348862943224560352034926063840350332633212427085228401615720437751) (470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G018082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((73909083161010599430957418818399204342557637423591693437376291542285367828470885258816115839118348862943224560352034926063840350332633212427085228401615720437751 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680) * (44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000 : Int) = (38167656830839426166231787570700386382899993027925566365109566306426284774040711338097669315905359097195522311052134951835763918591033273324246944597552403595634913043169628231 : Int) * 470762653706433433220131284918432561709024463024002267544445278206430968815092933696039289301862908925843557518316438572494523710360561488729540704387051741511680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogK : Rat) * L2.lo)) = N3.frac (38167656830839426166231787570700386382899993027925566365109566306426284774040711338097669315905359097195522311052134951835763918591033273324246944597552403595634913043169628231) (44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((862181053952089334009925919263911875390782372853531655065956434553679424013049484989851441534297168727338203366949951633117273839437662808 : Int) * 40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 + (339808405194367533645972434687702665181171225295739568678811986939570570088539583879925613154411923494243121099439601240401125298602046316619705257 : Int) * 5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465) * (128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640 : Int) = (20157022680277780443748714743868439190736459223394342027081779672423965484045311428759504117111512852886407501427336526969861983916793428732014348040637321880113 : Int) * 5491647624009351931841147244462979214526262219068650052788830175917862534710081900064413072739915974333036774565181318558526629254621589465 * 40351084603408579990296967278722791003630668259200194360952452417694083041293680031089081940159677907929447787284266163356673460888048127605389203233175863558144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) = N3.frac (20157022680277780443748714743868439190736459223394342027081779672423965484045311428759504117111512852886407501427336526969861983916793428732014348040637321880113) (128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286421996233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20157022680277780443748714743868439190736459223394342027081779672423965484045311428759504117111512852886407501427336526969861983916793428732014348040637321880113 : Int) * 1286421996233 + (1 : Int) * 128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640) * (1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040 : Int) = (221727249484153426775462539521102923827449194598998530384661245728705939414519203438247943006440840977542904134833134942111287507844886190971429000338569552132123 : Int) * 128389814647209118150944895886845244102461217188364254784848712238117536949570800098919806173235338797957333868631755974316688284643789496926238373923741384048640 * 1286421996233 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) / q11EdgeS001G018082P05LogDown)) = N3.frac (221727249484153426775462539521102923827449194598998530384661245728705939414519203438247943006440840977542904134833134942111287507844886190971429000338569552132123) (1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G018082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((221727249484153426775462539521102923827449194598998530384661245728705939414519203438247943006440840977542904134833134942111287507844886190971429000338569552132123 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040) * (134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000 : Int) = (114502970492625245326469655755907674947214981924102888876294450995515754912230994363606637898766938000757990685147926585043090508500792983788015729104470953928561483334331535147 : Int) * 1412287961119300299660393854755297685127073389072006802633335834619292906445278801088117867905588726777530672554949315717483571131081684466188622113161155224535040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) / q11EdgeS001G018082P05LogDown)) + ((q11EdgeS001G018082P05LogK : Rat) * L2.hi)) = N3.frac (114502970492625245326469655755907674947214981924102888876294450995515754912230994363606637898766938000757990685147926585043090508500792983788015729104470953928561483334331535147) (134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934745184102 : Int) * 44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000 ≤ (38167656830839426166231787570700386382899993027925566365109566306426284774040711338097669315905359097195522311052134951835763918591033273324246944597552403595634913043169628231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11990267900087154201911267767658975048663836538173397153164766315241665646089462597116054018602477493327603559531410192077548679021851810643934021115418592311651694751573344256 rfl
  have hInt114 : (38167656830839426166231787570700386382899993027925566365109566306426284774040711338097669315905359097195522311052134951835763918591033273324246944597552403595634913043169628231 : Int) * 1099511627776 < ((934745184102 : Int)+1) * 44895425196307509729397896282046562357809492399597384218639877148287865525731366510013512544809618847450595619041103226899578448329979084847406454504685568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32905157296220355527486628514387587309145655861423987065475110833046199879641903912897458526207141354122992059509693034822029769308127274203472433389266975688348305248426655743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogK : Rat) * L2.lo))) = N3.frac (934745184102) 1099511627776 := root129_rdn_cert (934745184102 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934745184104 : Int)-1) * 134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000 < (114502970492625245326469655755907674947214981924102888876294450995515754912230994363606637898766938000757990685147926585043090508500792983788015729104470953928561483334331535147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18895799035486925140875975277128454596875373289279005454860883928549408075167520084546684528292437713298402414651824371510341312075940894589902504442762047027962234326925443071 rfl
  have hInt118 : (114502970492625245326469655755907674947214981924102888876294450995515754912230994363606637898766938000757990685147926585043090508500792983788015729104470953928561483334331535147 : Int) * 1099511627776 ≤ (934745184104 : Int) * 134686275588922529188193688846139687073428477198792152655919631444863596577194099530040537634428856542351786857123309680698735344989937254542219363514056704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115790476553435604047317713569011232476553103909513147201058747516314188502026579445493853106136418829053384442471485309188394032913996359952316859071294656972037765673074556928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) / q11EdgeS001G018082P05LogDown)) + ((q11EdgeS001G018082P05LogK : Rat) * L2.hi))) = N3.frac (934745184104) 1099511627776 := root129_rup_cert (934745184104 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G018082P05LogPositive.lo = N3.frac (467372592051) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G018082P05LogPositive.hi = N3.frac (116843148013) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934745184102 : Int) * 549755813888 = (467372592051 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogK : Rat) * L2.lo))) = q11EdgeS001G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934745184104 : Int) * 137438953472 = (116843148013 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P05LogY * q11EdgeS001G018082P05LogP6) / ((1 : Rat) - (q11EdgeS001G018082P05LogY ^ 2))))) + ((q11EdgeS001G018082P05LogUp - q11EdgeS001G018082P05LogDown) / q11EdgeS001G018082P05LogDown)) + ((q11EdgeS001G018082P05LogK : Rat) * L2.hi))) = q11EdgeS001G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G018082P05LogValue : QI := ⟨((467372592051 : Rat) / 549755813888), ((116843148013 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082P05LogValue_exact : logI q11EdgeS001G018082P05LogArgument = q11EdgeS001G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P05LogArgument q11EdgeS001G018082P05LogK q11EdgeS001G018082P05LogPositive q11EdgeS001G018082P05LogValue q11EdgeS001G018082P05LogK_exact q11EdgeS001G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05LogArgument = N3.frac (14683949862566816779659251770375312467691529) (6275224484207532876625471754372064006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6275224484207532876625471754372064006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6275224484207532876625471754372064006249999 rfl
  have hInt7 : (0 : Int) * 6275224484207532876625471754372064006250000 < (14683949862566816779659251770375312467691529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14683949862566816779659251770375312467691528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P05LogPositive.lo = N3.frac (467372592051) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G018082P05LogPositive.hi = N3.frac (116843148013) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G018082P05LogValue.lo = N3.frac (467372592051) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G018082P05LogValue.hi = N3.frac (116843148013) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467372592051 : Int) * 549755813888 = (467372592051 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G018082P05LogPositive.lo = q11EdgeS001G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116843148013 : Int) * 137438953472 = (116843148013 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G018082P05LogPositive.hi = q11EdgeS001G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P05AtanMagnitude : Rat := ((3823333179723707339773 : Rat) / 257047192925000000000)
def q11EdgeS001G018082P05AtanReduced : Rat := ((257047192925000000000 : Rat) / 3823333179723707339773)
def q11EdgeS001G018082P05AtanRatio : Rat := ((257047192925000000000 : Rat) / 3823333179723707339773)
def q11EdgeS001G018082P05AtanDown : Rat := ((73921461777 : Rat) / 1099511627776)
def q11EdgeS001G018082P05AtanUp : Rat := ((36960730889 : Rat) / 549755813888)
def q11EdgeS001G018082P05AtanIndex : Nat := 0
theorem q11EdgeS001G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P05AtanArgument = q11EdgeS001G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P05AtanArgument = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt5 : (0 : Int) * 257047192925000000000 ≤ (3823333179723707339773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823333179723707339773 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P05AtanMagnitude = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hInt8 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3823333179723707339773 : Int) * 257047192925000000000 = (3823333179723707339773 : Int) * 257047192925000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P05AtanArgument = q11EdgeS001G018082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P05AtanMagnitude = q11EdgeS001G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P05AtanMagnitude = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt5 : (1 : Int) * 257047192925000000000 < (3823333179723707339773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3566285986798707339772 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 257047192925000000000 * (3823333179723707339773 : Int) = (257047192925000000000 : Int) * 1 * (3823333179723707339773 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P05AtanMagnitude) = N3.frac (257047192925000000000) (3823333179723707339773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P05AtanReduced = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hInt14 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (257047192925000000000 : Int) * 3823333179723707339773 = (257047192925000000000 : Int) * 3823333179723707339773 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P05AtanMagnitude) = q11EdgeS001G018082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P05AtanIndex_exact : atIdx q11EdgeS001G018082P05AtanReduced = q11EdgeS001G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P05AtanReduced = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3823333179723707339773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3823333179723707339772 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (257047192925000000000 : Int) * 8 < (1 : Int) * 3823333179723707339773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1766955636323707339772 rfl
  have hBridge13 : q11EdgeS001G018082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P05AtanIndex]
theorem q11EdgeS001G018082P05AtanRatio_exact : (q11EdgeS001G018082P05AtanReduced - (q11EdgeS001G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P05AtanReduced * ((q11EdgeS001G018082P05AtanIndex : Rat) / 4)) = q11EdgeS001G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P05AtanReduced = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((257047192925000000000 : Int) * 1 - (0 : Int) * 3823333179723707339773) * (3823333179723707339773 : Int) = (257047192925000000000 : Int) * 3823333179723707339773 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P05AtanReduced - ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (257047192925000000000) (3823333179723707339773) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257047192925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3823333179723707339773 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P05AtanReduced * ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P05AtanReduced * ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (257047192925000000000 : Int) * 1 * (3823333179723707339773 : Int) = (257047192925000000000 : Int) * 3823333179723707339773 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P05AtanReduced - ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P05AtanReduced * ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (257047192925000000000) (3823333179723707339773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P05AtanRatio = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hInt35 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3823333179723707339773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (257047192925000000000 : Int) * 3823333179723707339773 = (257047192925000000000 : Int) * 3823333179723707339773 := rfl
  have hBridge38 : ((q11EdgeS001G018082P05AtanReduced - ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P05AtanReduced * ((q11EdgeS001G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P05AtanDown_exact : rdn q11EdgeS001G018082P05AtanRatio = q11EdgeS001G018082P05AtanDown := by
  have hBridge1 : q11EdgeS001G018082P05AtanRatio = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hInt2 : 0 < (3823333179723707339773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73921461777 : Int) * 3823333179723707339773 ≤ (257047192925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2536357147035828643379 rfl
  have hInt4 : (257047192925000000000 : Int) * 1099511627776 < ((73921461777 : Int)+1) * 3823333179723707339773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286976032687878696393 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P05AtanRatio) = N3.frac (73921461777) 1099511627776 := root129_rdn_cert (73921461777 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73921461777 : Int) * 1099511627776 = (73921461777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P05AtanRatio) = q11EdgeS001G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P05AtanUp_exact : rup q11EdgeS001G018082P05AtanRatio = q11EdgeS001G018082P05AtanUp := by
  have hBridge1 : q11EdgeS001G018082P05AtanRatio = N3.frac (257047192925000000000) (3823333179723707339773) := rfl
  have hInt2 : 0 < (3823333179723707339773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73921461778 : Int)-1) * 3823333179723707339773 < (257047192925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2536357147035828643378 rfl
  have hInt4 : (257047192925000000000 : Int) * 1099511627776 ≤ (73921461778 : Int) * 3823333179723707339773 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286976032687878696394 rfl
  have hBridge5 : (rup q11EdgeS001G018082P05AtanRatio) = N3.frac (73921461778) 1099511627776 := root129_rup_cert (73921461778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P05AtanUp = N3.frac (36960730889) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73921461778 : Int) * 549755813888 = (36960730889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P05AtanRatio) = q11EdgeS001G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P05AtanH0 : Rat := ((992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G018082P05AtanH1 : Rat := ((820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G018082P05AtanH2 : Rat := ((135609521245506585606687002914039139227951326534241516858601876208259828157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G018082P05AtanH3 : Rat := ((16020208743732468361014803930795990251378392839111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G018082P05AtanH4 : Rat := ((13249004573159684673788375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P05AtanP1 : Rat := ((5464382511248471997729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P05AtanP2 : Rat := ((29859476229238157198788896968693440181157441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P05AtanP3 : Rat := ((163163599702088456760751191855606968855497003790704100028743451489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P05AtanP4 : Rat := ((891588320684438558873061312102998842742779931788203813828110447155921440592098429668481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P05AtanP5 : Rat := ((4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P05AtanP6 : Rat := ((26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P05AtanH6_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 6 0 = q11EdgeS001G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P05AtanH5_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 5 1 = q11EdgeS001G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5464382511248471997729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH6)) = q11EdgeS001G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 5 0 q11EdgeS001G018082P05AtanH6 q11EdgeS001G018082P05AtanH5 q11EdgeS001G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ddf05b0002ea460 : q11EdgeS001G018082P05AtanH4 = N3.frac (13249004573159684673788375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanH4_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 4 2 = q11EdgeS001G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH4 = N3.frac (13249004573159684673788375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ddf05b0002ea460
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5464382511248471997729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5464382511248471997729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH5) = N3.frac (-5464382511248471997729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5464382511248471997729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249004573159684673788375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH5)) = N3.frac (13249004573159684673788375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249004573159684673788375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249004573159684673788375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH5)) = q11EdgeS001G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 4 1 q11EdgeS001G018082P05AtanH5 q11EdgeS001G018082P05AtanH4 q11EdgeS001G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d08182ea70206af9 : q11EdgeS001G018082P05AtanH3 = N3.frac (16020208743732468361014803930795990251378392839111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanH3_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 3 3 = q11EdgeS001G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH3 = N3.frac (16020208743732468361014803930795990251378392839111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d08182ea70206af9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH4 = N3.frac (13249004573159684673788375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ddf05b0002ea460
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5464382511248471997729 : Int) * (13249004573159684673788375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8044180986780534175104175583303280690980733375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH4) = N3.frac (-8044180986780534175104175583303280690980733375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8044180986780534175104175583303280690980733375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16020208743732468361014803930795990251378392839111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH4)) = N3.frac (16020208743732468361014803930795990251378392839111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16020208743732468361014803930795990251378392839111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16020208743732468361014803930795990251378392839111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH4)) = q11EdgeS001G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 3 2 q11EdgeS001G018082P05AtanH4 q11EdgeS001G018082P05AtanH3 q11EdgeS001G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ca999835bf32933 : q11EdgeS001G018082P05AtanH2 = N3.frac (135609521245506585606687002914039139227951326534241516858601876208259828157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanH2_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 2 4 = q11EdgeS001G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH2 = N3.frac (135609521245506585606687002914039139227951326534241516858601876208259828157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ca999835bf32933
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH3 = N3.frac (16020208743732468361014803930795990251378392839111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d08182ea70206af9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5464382511248471997729 : Int) * (16020208743732468361014803930795990251378392839111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-87540548485801554245380928633117298152986705036228583352360258254378919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH3) = N3.frac (-87540548485801554245380928633117298152986705036228583352360258254378919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-87540548485801554245380928633117298152986705036228583352360258254378919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135609521245506585606687002914039139227951326534241516858601876208259828157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH3)) = N3.frac (135609521245506585606687002914039139227951326534241516858601876208259828157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135609521245506585606687002914039139227951326534241516858601876208259828157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135609521245506585606687002914039139227951326534241516858601876208259828157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH3)) = q11EdgeS001G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 2 3 q11EdgeS001G018082P05AtanH3 q11EdgeS001G018082P05AtanH2 q11EdgeS001G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4671128f50ac0c46 : q11EdgeS001G018082P05AtanH1 = N3.frac (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanH1_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 1 5 = q11EdgeS001G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH1 = N3.frac (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4671128f50ac0c46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH2 = N3.frac (135609521245506585606687002914039139227951326534241516858601876208259828157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ca999835bf32933
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5464382511248471997729 : Int) * (135609521245506585606687002914039139227951326534241516858601876208259828157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-741022296252724292379449072964800785841982220457424224192194347881830039324310037379868034255453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH2) = N3.frac (-741022296252724292379449072964800785841982220457424224192194347881830039324310037379868034255453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-741022296252724292379449072964800785841982220457424224192194347881830039324310037379868034255453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH2)) = N3.frac (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH2)) = q11EdgeS001G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 1 4 q11EdgeS001G018082P05AtanH2 q11EdgeS001G018082P05AtanH1 q11EdgeS001G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28bb09ce626c0517 : q11EdgeS001G018082P05AtanH0 = N3.frac (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanH0_exact : hsum (-q11EdgeS001G018082P05AtanDown ^ 2) 0 6 = q11EdgeS001G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge8 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (-5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P05AtanH0 = N3.frac (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28bb09ce626c0517
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P05AtanH1 = N3.frac (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4671128f50ac0c46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5464382511248471997729 : Int) * (820131941940792208844945009656383161764515294445939043757034435967909104307573681646700799367815401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1493838213485837388504256634363882779604457331800903743184119945840487386272524499238834466952943181167238074650987741443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH1) = N3.frac (-1493838213485837388504256634363882779604457331800903743184119945840487386272524499238834466952943181167238074650987741443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1493838213485837388504256634363882779604457331800903743184119945840487386272524499238834466952943181167238074650987741443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH1)) = N3.frac (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P05AtanDown ^ 2)) * q11EdgeS001G018082P05AtanH1)) = q11EdgeS001G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P05AtanDown ^ 2) 0 5 q11EdgeS001G018082P05AtanH1 q11EdgeS001G018082P05AtanH0 q11EdgeS001G018082P05AtanH1_exact hBridge33
theorem q11EdgeS001G018082P05AtanP0_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a3502c843d80493 : q11EdgeS001G018082P05AtanP1 = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP1_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP1 = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a3502c843d80493
  have hBridge2 : q11EdgeS001G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP0 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5464382511248471997729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5464382511248471997729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP0 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 0 q11EdgeS001G018082P05AtanP0 q11EdgeS001G018082P05AtanP1 q11EdgeS001G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_661285cc7ecd7710 : q11EdgeS001G018082P05AtanP2 = N3.frac (29859476229238157198788896968693440181157441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP2_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP2 = N3.frac (29859476229238157198788896968693440181157441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661285cc7ecd7710
  have hBridge2 : q11EdgeS001G018082P05AtanP1 = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a3502c843d80493
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5464382511248471997729 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29859476229238157198788896968693440181157441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP1 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (29859476229238157198788896968693440181157441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29859476229238157198788896968693440181157441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29859476229238157198788896968693440181157441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP1 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 1 q11EdgeS001G018082P05AtanP1 q11EdgeS001G018082P05AtanP2 q11EdgeS001G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1867fd234b3d5aa3 : q11EdgeS001G018082P05AtanP3 = N3.frac (163163599702088456760751191855606968855497003790704100028743451489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP3_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP3 = N3.frac (163163599702088456760751191855606968855497003790704100028743451489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1867fd234b3d5aa3
  have hBridge2 : q11EdgeS001G018082P05AtanP2 = N3.frac (29859476229238157198788896968693440181157441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661285cc7ecd7710
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29859476229238157198788896968693440181157441 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (163163599702088456760751191855606968855497003790704100028743451489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP2 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (163163599702088456760751191855606968855497003790704100028743451489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163163599702088456760751191855606968855497003790704100028743451489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (163163599702088456760751191855606968855497003790704100028743451489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP2 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 2 q11EdgeS001G018082P05AtanP2 q11EdgeS001G018082P05AtanP3 q11EdgeS001G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3c832304144d4b3 : q11EdgeS001G018082P05AtanP4 = N3.frac (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP4_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP4 = N3.frac (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3c832304144d4b3
  have hBridge2 : q11EdgeS001G018082P05AtanP3 = N3.frac (163163599702088456760751191855606968855497003790704100028743451489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1867fd234b3d5aa3
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163163599702088456760751191855606968855497003790704100028743451489 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP3 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP3 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 3 q11EdgeS001G018082P05AtanP3 q11EdgeS001G018082P05AtanP4 q11EdgeS001G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bd001fa3d3869c12 : q11EdgeS001G018082P05AtanP5 = N3.frac (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP5_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP5 = N3.frac (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd001fa3d3869c12
  have hBridge2 : q11EdgeS001G018082P05AtanP4 = N3.frac (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3c832304144d4b3
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (891588320684438558873061312102998842742779931788203813828110447155921440592098429668481 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP4 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP4 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 4 q11EdgeS001G018082P05AtanP4 q11EdgeS001G018082P05AtanP5 q11EdgeS001G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65da7e3578b64ec1 : q11EdgeS001G018082P05AtanP6 = N3.frac (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanP6_exact : (q11EdgeS001G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P05AtanP6 = N3.frac (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65da7e3578b64ec1
  have hBridge2 : q11EdgeS001G018082P05AtanP5 = N3.frac (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd001fa3d3869c12
  have hBridge3 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73921461777 : Int) * (73921461777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5464382511248471997729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P05AtanDown ^ 2) = (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanDown) := pow_two q11EdgeS001G018082P05AtanDown
  have hBridge10 : (q11EdgeS001G018082P05AtanDown ^ 2) = N3.frac (5464382511248471997729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4871979626781440342152306844212286830077020019453307519728252040553694207883475430566713393767722277254879649 : Int) * (5464382511248471997729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P05AtanP5 * (q11EdgeS001G018082P05AtanDown ^ 2)) = N3.frac (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P05AtanP5 * (q11EdgeS001G018082P05AtanDown ^ 2)) = q11EdgeS001G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P05AtanDown ^ 2) 5 q11EdgeS001G018082P05AtanP5 q11EdgeS001G018082P05AtanP6 q11EdgeS001G018082P05AtanP5_exact hBridge19
def q11EdgeS001G018082P05AtanSeries : QI := ⟨((1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Rat) / (5005 * 2 ^ 520)), ((1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082P05AtanShifted : QI := ⟨((1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Rat) / (5005 * 2 ^ 520)), ((1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082P05AtanPositive : QI := ⟨((492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G018082P05AtanValue : QI := ⟨((413324609773 : Rat) / 274877906944), ((826649219547 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_07f29421985a5074 : q11EdgeS001G018082P05AtanSeries.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f23c9805ebd2a98 : q11EdgeS001G018082P05AtanSeries.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanSeries_exact : atser q11EdgeS001G018082P05AtanRatio = q11EdgeS001G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P05AtanRatio q11EdgeS001G018082P05AtanDown q11EdgeS001G018082P05AtanUp q11EdgeS001G018082P05AtanH0 q11EdgeS001G018082P05AtanP6 q11EdgeS001G018082P05AtanSeries
    q11EdgeS001G018082P05AtanDown_exact q11EdgeS001G018082P05AtanUp_exact q11EdgeS001G018082P05AtanH0_exact q11EdgeS001G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05AtanDown = N3.frac (73921461777) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P05AtanUp = N3.frac (36960730889) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P05AtanH0 = N3.frac (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28bb09ce626c0517
  have hBridge7 : q11EdgeS001G018082P05AtanP6 = N3.frac (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65da7e3578b64ec1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73921461777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73921461777 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (73921461777 : Int) * (992672364849973969629024624586795688837332272907450148696619732322308847090211335433174626545900121921655483134856797208317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (73379792275341549135376902656184591931297243182376608825410141911967524884567994903075543893979005398691295585115784871203245421999309 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) = N3.frac (73379792275341549135376902656184591931297243182376608825410141911967524884567994903075543893979005398691295585115784871203245421999309) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73921461777 : Int) * (26622360267743360335808293930093838694755723467334327319076537684865126249718058591810726848734197715695904815832995803500496317121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) = N3.frac (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat)) = N3.frac (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((73379792275341549135376902656184591931297243182376608825410141911967524884567994903075543893979005398691295585115784871203245421999309 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) - ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat))) = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((73379792275341549135376902656184591931297243182376608825410141911967524884567994903075543893979005398691295585115784871203245421999309 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1967963786945514297108990684153012807097588782642536384997123163409257501468812825221183089967292657273575540799029023703863341306589272184017 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1153239431755041478139792871284303696351979245142112535376183276791250668914734848479064285055601807304734840275344415422441933171637755262398342895634941267537 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) + ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat))) = N3.frac (1153239431755041478139792871284303696351979245142112535376183276791250668914734848479064285055601807304734840275344415422441933171637755262398342895634941267537) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36960730889 : Int) * 1099511627776 - (73921461777 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P05AtanUp - q11EdgeS001G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1153239431755041478139792871284303696351979245142112535376183276791250668914734848479064285055601807304734840275344415422441933171637755262398342895634941267537 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) + ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P05AtanUp - q11EdgeS001G018082P05AtanDown)) = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P05AtanSeries.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f29421985a5074
  have hBridge52 : q11EdgeS001G018082P05AtanSeries.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f23c9805ebd2a98
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) - ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat))) = q11EdgeS001G018082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanH0) + ((q11EdgeS001G018082P05AtanDown * q11EdgeS001G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P05AtanUp - q11EdgeS001G018082P05AtanDown)) = q11EdgeS001G018082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26971a1cc74faf38 : q11EdgeS001G018082P05AtanShifted.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf10c77977396976 : q11EdgeS001G018082P05AtanShifted.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanShifted_exact : atanS q11EdgeS001G018082P05AtanReduced = q11EdgeS001G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P05AtanReduced q11EdgeS001G018082P05AtanRatio q11EdgeS001G018082P05AtanIndex q11EdgeS001G018082P05AtanSeries q11EdgeS001G018082P05AtanShifted
    q11EdgeS001G018082P05AtanIndex_exact q11EdgeS001G018082P05AtanRatio_exact q11EdgeS001G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05AtanSeries.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f29421985a5074
  have hBridge5 : q11EdgeS001G018082P05AtanSeries.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f23c9805ebd2a98
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P05AtanSeries.lo) = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P05AtanSeries.hi) = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P05AtanShifted.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26971a1cc74faf38
  have hBridge17 : q11EdgeS001G018082P05AtanShifted.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf10c77977396976
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P05AtanSeries.lo) = q11EdgeS001G018082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P05AtanSeries.hi) = q11EdgeS001G018082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d85dbbc2b21d998b : q11EdgeS001G018082P05AtanPositive.lo = N3.frac (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2353238627f48af7 : q11EdgeS001G018082P05AtanPositive.hi = N3.frac (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P05AtanPositive_exact : atanP q11EdgeS001G018082P05AtanMagnitude = q11EdgeS001G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P05AtanMagnitude q11EdgeS001G018082P05AtanReduced q11EdgeS001G018082P05AtanShifted q11EdgeS001G018082P05AtanPositive
    q11EdgeS001G018082P05AtanReduced_exact q11EdgeS001G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05AtanMagnitude = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt7 : (1 : Int) * 257047192925000000000 < (3823333179723707339773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3566285986798707339772 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P05AtanShifted.lo = N3.frac (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26971a1cc74faf38
  have hBridge24 : q11EdgeS001G018082P05AtanShifted.hi = N3.frac (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf10c77977396976
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1153239431770665829634124412402368590487094042502384269080221457401300749497659834031857211984303939350567617590999349212704573319229472380673180763592923598417 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P05AtanShifted.hi) = N3.frac (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1153239431755039962807676923238294922429152447322251070232820642038234221129899023350788154069726386993755565459998314769275517919289503287625536821895359574447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P05AtanShifted.lo) = N3.frac (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P05AtanPositive.lo = N3.frac (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85dbbc2b21d998b
  have hBridge46 : q11EdgeS001G018082P05AtanPositive.hi = N3.frac (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2353238627f48af7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P05AtanShifted.hi) = q11EdgeS001G018082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P05AtanShifted.lo) = q11EdgeS001G018082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P05AtanValue_exact : atanI q11EdgeS001G018082P05AtanArgument = q11EdgeS001G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P05AtanArgument q11EdgeS001G018082P05AtanMagnitude q11EdgeS001G018082P05AtanPositive q11EdgeS001G018082P05AtanValue
    q11EdgeS001G018082P05AtanMagnitude_exact q11EdgeS001G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05AtanArgument = N3.frac (3823333179723707339773) (257047192925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt7 : (0 : Int) * 257047192925000000000 ≤ (3823333179723707339773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823333179723707339773 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P05AtanPositive.lo = N3.frac (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85dbbc2b21d998b
  have hBridge10 : q11EdgeS001G018082P05AtanPositive.hi = N3.frac (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2353238627f48af7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1653298439092 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 135374129700815225783023040524059877160811941672295780885907090386754292047796866511111542236663802000471141505729432322858923755505816657091420994714105848901416527748661248 rfl
  have hInt13 : (492700880764189715537444720390541422545853769600112448378489598789467187044747328640769324820401584499295187709927567207185244959568394905323312168524307938292260555543999923 : Int) * 1099511627776 < ((1653298439092 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192292270149588575405297248128382797976073927136615004541370375559668700972311056432703794005159204130332615575439330785163723624737311187546764616982431751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P05AtanPositive.lo) = N3.frac (1653298439092) 1099511627776 := root129_rdn_cert (1653298439092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1653298439094 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 135405910319956555883952794699440142653460191447054869029574005328937026715722080304881380072515774091996097478450305733447103416825804417262450858463912127319828135344603135 rfl
  have hInt17 : (492700880764487755296362400556527634744428839579372685719006349593531167858781009265046976931394792883026945439167555239766240051888376925305404698136735049530260138387638861 : Int) * 1099511627776 ≤ (1653298439094 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192260489530447245304367493953002532483425677361855916397703460617485966304385842638933956169307232038807659602718457374575543963417323427375734753232625472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G018082P05AtanPositive.hi) = N3.frac (1653298439094) 1099511627776 := root129_rup_cert (1653298439094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P05AtanValue.lo = N3.frac (413324609773) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G018082P05AtanValue.hi = N3.frac (826649219547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653298439092 : Int) * 274877906944 = (413324609773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P05AtanPositive.lo) = q11EdgeS001G018082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653298439094 : Int) * 549755813888 = (826649219547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P05AtanPositive.hi) = q11EdgeS001G018082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P05 : EV := ⟨⟨((-99394748799 : Rat) / 137438953472), ((-397578995195 : Rat) / 549755813888)⟩, ⟨((467372592051 : Rat) / 1099511627776), ((116843148013 : Rat) / 274877906944)⟩, ⟨((413324609773 : Rat) / 274877906944), ((826649219547 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G018082P05AtU_exact : edge q11EdgeS001G018082P05U q11EdgeS001G018082Y = q11EdgeS001G018082P05 := by
  refine q11Edge082_exact q11EdgeS001G018082P05U q11EdgeS001G018082Y q11EdgeS001G018082P05LogArgument q11EdgeS001G018082P05AtanArgument q11EdgeS001G018082P05LogValue q11EdgeS001G018082P05AtanValue q11EdgeS001G018082P05
    q11EdgeS001G018082P05LogArgument_exact q11EdgeS001G018082P05AtanArgument_exact q11EdgeS001G018082P05LogValue_exact q11EdgeS001G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P05U = N3.frac (3823333179723707339773) (2505039816890648322500) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (2505039816890648322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505039816890648322499 rfl
  have hInt18 : (0 : Int) * 2505039816890648322500 ≤ (3823333179723707339773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823333179723707339773 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P05LogValue.lo = N3.frac (467372592051) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G018082P05LogValue.hi = N3.frac (116843148013) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467372592051 : Int) * (1099511627776 : Int) = (467372592051 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) = N3.frac (467372592051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116843148013 : Int) * (274877906944 : Int) = (116843148013 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) = N3.frac (116843148013) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P05AtanValue.lo = N3.frac (413324609773) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G018082P05AtanValue.hi = N3.frac (826649219547) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467372592051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632139035725 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-632139035725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110172816268525188642557552230400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3823333179723707339773 : Int) * (-632139035725 : Int) * (110172816268525188642557552230400 : Int) = (-96675125979437699187448366415617 : Int) * 2505039816890648322500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (-96675125979437699187448366415617) (110172816268525188642557552230400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (413324609773 : Int) * (2151812817744632590674952192 : Int) = (332012283465533348300078125 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.lo) = N3.frac (332012283465533348300078125) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110172816268525188642557552230400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110172816268525188642557552230400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-96675125979437699187448366415617 : Int) * 2151812817744632590674952192 + (332012283465533348300078125 : Int) * 110172816268525188642557552230400) * (110172816268525188642557552230400 : Int) = (-79676097066002391754484366415617 : Int) * 110172816268525188642557552230400 * 2151812817744632590674952192 := rfl
  have hBridge57 : ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.lo)) = N3.frac (-79676097066002391754484366415617) (110172816268525188642557552230400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116843148013 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158034758931 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-158034758931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3823333179723707339773 : Int) * (-158034758931 : Int) * (688580101678282429015984701440000 : Int) = (-604219537370529786626621363262663 : Int) * 2505039816890648322500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604219537370529786626621363262663) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (826649219547 : Int) * (4303625635489265181349904384 : Int) = (664024566931869969078046875 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.hi) = N3.frac (664024566931869969078046875) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604219537370529786626621363262663 : Int) * 4303625635489265181349904384 + (664024566931869969078046875 : Int) * 688580101678282429015984701440000) * (688580101678282429015984701440000 : Int) = (-497975606661430591574133863262663 : Int) * 688580101678282429015984701440000 * 4303625635489265181349904384 := rfl
  have hBridge77 : ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.hi)) = N3.frac (-497975606661430591574133863262663) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110172816268525188642557552230400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-795157990392 : Int) * 110172816268525188642557552230400 ≤ (-79676097066002391754484366415617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28665775566419373548367152939008 rfl
  have hInt80 : (-79676097066002391754484366415617 : Int) * 1099511627776 < ((-795157990392 : Int)+1) * 110172816268525188642557552230400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81507040702105815094190399291391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.lo))) = N3.frac (-795157990392) 1099511627776 := root129_rdn_cert (-795157990392 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688580101678282429015984701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-795157990390 : Int)-1) * 688580101678282429015984701440000 < (-497975606661430591574133863262663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682844006357948639776522488512511 rfl
  have hInt84 : (-497975606661430591574133863262663 : Int) * 1099511627776 ≤ (-795157990390 : Int) * 688580101678282429015984701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5736095320333789239462212927488 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.hi))) = N3.frac (-795157990390) 1099511627776 := root129_rup_cert (-795157990390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P05.g.lo = N3.frac (-99394748799) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-795157990392 : Int) * 137438953472 = (-99394748799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.lo))) = q11EdgeS001G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P05.g.hi = N3.frac (-397578995195) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-795157990390 : Int) * 549755813888 = (-397578995195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P05AtanValue.hi))) = q11EdgeS001G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P05.l.lo = N3.frac (467372592051) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467372592051 : Int) * 1099511627776 = (467372592051 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.lo) = q11EdgeS001G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P05.l.hi = N3.frac (116843148013) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116843148013 : Int) * 274877906944 = (116843148013 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P05LogValue.hi) = q11EdgeS001G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P05.a.lo = N3.frac (413324609773) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (413324609773 : Int) * 274877906944 = (413324609773 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G018082P05AtanValue.lo = q11EdgeS001G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P05.a.hi = N3.frac (826649219547) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826649219547 : Int) * 549755813888 = (826649219547 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G018082P05AtanValue.hi = q11EdgeS001G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P05_exact : edge (q11EdgeS001G018082X - pinnedEdge 5) q11EdgeS001G018082Y = q11EdgeS001G018082P05 := by
  rw [q11EdgeS001G018082P05U_exact]
  exact q11EdgeS001G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
