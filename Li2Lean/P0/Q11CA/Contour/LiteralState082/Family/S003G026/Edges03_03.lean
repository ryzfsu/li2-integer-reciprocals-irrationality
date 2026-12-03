/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P03U : Rat := ((137541986344491927471 : Rat) / 80227539545289051250)
def q11EdgeS003G026082P03LogArgument : Rat := ((19779198603639209604030548529684724455841 : Rat) / 6436458101490918548204896913125126562500)
def q11EdgeS003G026082P03AtanArgument : Rat := ((137541986344491927471 : Rat) / 29349626846875000000)
theorem q11EdgeS003G026082P03U_exact : q11EdgeS003G026082X - pinnedEdge 3 = q11EdgeS003G026082P03U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (20 : Int) * 320910158181156205000) * (80227539545289051250 : Int) = (137541986344491927471 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 3) = N3.frac (137541986344491927471) (80227539545289051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P03U = N3.frac (137541986344491927471) (80227539545289051250) := rfl
  have hInt9 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137541986344491927471 : Int) * 80227539545289051250 = (137541986344491927471 : Int) * 80227539545289051250 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 3) = q11EdgeS003G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P03LogArgument_exact : q11EdgeS003G026082P03U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P03LogArgument := by
  have hBridge1 : q11EdgeS003G026082P03U = N3.frac (137541986344491927471) (80227539545289051250) := rfl
  have hInt2 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137541986344491927471 : Int) * (137541986344491927471 : Int) * (6436458101490918548204896913125126562500 : Int) = (18917798007588403849333282904684724455841 : Int) * 80227539545289051250 * 80227539545289051250 := rfl
  have hBridge6 : (q11EdgeS003G026082P03U * q11EdgeS003G026082P03U) = N3.frac (18917798007588403849333282904684724455841) (6436458101490918548204896913125126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03U ^ 2) = (q11EdgeS003G026082P03U * q11EdgeS003G026082P03U) := pow_two q11EdgeS003G026082P03U
  have hBridge8 : (q11EdgeS003G026082P03U ^ 2) = N3.frac (18917798007588403849333282904684724455841) (6436458101490918548204896913125126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((18917798007588403849333282904684724455841 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 6436458101490918548204896913125126562500) * (6436458101490918548204896913125126562500 : Int) = (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P03U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P03LogArgument = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := rfl
  have hInt23 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 = (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 := rfl
  have hBridge26 : ((q11EdgeS003G026082P03U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P03AtanArgument_exact : q11EdgeS003G026082P03U / q11EdgeS003G026082Y = q11EdgeS003G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P03U = N3.frac (137541986344491927471) (80227539545289051250) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137541986344491927471 : Int) * 64182031636231241 * (29349626846875000000 : Int) = (137541986344491927471 : Int) * 80227539545289051250 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P03U / q11EdgeS003G026082Y) = N3.frac (137541986344491927471) (29349626846875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P03AtanArgument = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hInt10 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (137541986344491927471 : Int) * 29349626846875000000 = (137541986344491927471 : Int) * 29349626846875000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P03U / q11EdgeS003G026082Y) = q11EdgeS003G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P03LogK : Int := 2
def q11EdgeS003G026082P03LogDown : Rat := ((844698221827 : Rat) / 1099511627776)
def q11EdgeS003G026082P03LogUp : Rat := ((211174555457 : Rat) / 274877906944)
def q11EdgeS003G026082P03LogY : Rat := ((-254813405949 : Rat) / 1944209849603)
theorem q11EdgeS003G026082P03LogK_exact : logRed q11EdgeS003G026082P03LogArgument = q11EdgeS003G026082P03LogK := by
  have hBridge1 : q11EdgeS003G026082P03LogArgument = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := rfl
  have hInt2 : (6436458101490918548204896913125126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1031041562566570635261462058454095781739 : Int) * 19779198603639209604030548529684724455841 + (3168384772035865353948832960270619342659 : Int) * 6436458101490918548204896913125126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P03LogArgument.num = (19779198603639209604030548529684724455841 : Int) ∧ q11EdgeS003G026082P03LogArgument.den = (6436458101490918548204896913125126562500 : Nat) := N3.canonical hInt2 (-1031041562566570635261462058454095781739) (3168384772035865353948832960270619342659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19779198603639209604030548529684724455841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19779198603639209604030548529684724455841 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19779198603639209604030548529684724455841 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6436458101490918548204896913125126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6436458101490918548204896913125126562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6436458101490918548204896913125126562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12872916202981837096409793826250253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19779198603639209604030548529684724455841 : Int) * 1 * (12872916202981837096409793826250253125000 : Int) = (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P03LogArgument / pow2z (1 : Int)) = N3.frac (19779198603639209604030548529684724455841) (12872916202981837096409793826250253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12872916202981837096409793826250253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12872916202981837096409793826250253124999 rfl
  have hInt41 : (4 : Int) * 12872916202981837096409793826250253125000 < (19779198603639209604030548529684724455841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7845930998990280426452470284053160867522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G026082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19779198603639209604030548529684724455841 : Int) - (Nat.log2 6436458101490918548204896913125126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G026082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G026082P03LogDown_exact : rdn (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK) = q11EdgeS003G026082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogArgument = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := rfl
  have hInt10 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19779198603639209604030548529684724455841 : Int) * 1 * (25745832405963674192819587652500506250000 : Int) = (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK) = N3.frac (19779198603639209604030548529684724455841) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25745832405963674192819587652500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (844698221827 : Int) * 25745832405963674192819587652500506250000 ≤ (19779198603639209604030548529684724455841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18664808115405602821272022931473822289616 rfl
  have hInt18 : (19779198603639209604030548529684724455841 : Int) * 1099511627776 < ((844698221827 : Int)+1) * 25745832405963674192819587652500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7081024290558071371547564721026683960383 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK)) = N3.frac (844698221827) 1099511627776 := root129_rdn_cert (844698221827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P03LogDown = N3.frac (844698221827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844698221827 : Int) * 1099511627776 = (844698221827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK)) = q11EdgeS003G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P03LogUp_exact : rup (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK) = q11EdgeS003G026082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogArgument = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := rfl
  have hInt10 : (6436458101490918548204896913125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19779198603639209604030548529684724455841 : Int) * 1 * (25745832405963674192819587652500506250000 : Int) = (19779198603639209604030548529684724455841 : Int) * 6436458101490918548204896913125126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK) = N3.frac (19779198603639209604030548529684724455841) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25745832405963674192819587652500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((844698221828 : Int)-1) * 25745832405963674192819587652500506250000 < (19779198603639209604030548529684724455841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18664808115405602821272022931473822289615 rfl
  have hInt18 : (19779198603639209604030548529684724455841 : Int) * 1099511627776 ≤ (844698221828 : Int) * 25745832405963674192819587652500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7081024290558071371547564721026683960384 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK)) = N3.frac (844698221828) 1099511627776 := root129_rup_cert (844698221828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P03LogUp = N3.frac (211174555457) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844698221828 : Int) * 274877906944 = (211174555457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P03LogArgument / pow2z q11EdgeS003G026082P03LogK)) = q11EdgeS003G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P03LogY_exact : logCoordinate q11EdgeS003G026082P03LogDown = q11EdgeS003G026082P03LogY := by
  have hBridge1 : q11EdgeS003G026082P03LogDown = N3.frac (844698221827) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((844698221827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254813405949 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P03LogDown - (1 : Rat)) = N3.frac (-254813405949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((844698221827 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1944209849603 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P03LogDown + (1 : Rat)) = N3.frac (1944209849603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-254813405949 : Int) * 1099511627776 * (1944209849603 : Int) = (-254813405949 : Int) * 1099511627776 * (1944209849603 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P03LogDown - (1 : Rat)) / (q11EdgeS003G026082P03LogDown + (1 : Rat))) = N3.frac (-254813405949) (1944209849603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P03LogDown = ((q11EdgeS003G026082P03LogDown - (1 : Rat)) / (q11EdgeS003G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P03LogDown = N3.frac (-254813405949) (1944209849603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt23 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-254813405949 : Int) * 1944209849603 = (-254813405949 : Int) * 1944209849603 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P03LogDown = q11EdgeS003G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P03LogH0 : Rat := ((42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724 : Rat) / 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695)
def q11EdgeS003G026082P03LogH1 : Rat := ((11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887 : Rat) / 33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565)
def q11EdgeS003G026082P03LogH2 : Rat := ((601476996936508517283172600490797163325548254735179163796642847547010262944 : Rat) / 2970445054191416658327784179911735044092823564171881546859923148359231464095)
def q11EdgeS003G026082P03LogH3 : Rat := ((22756817124609395747746018432567315491186830629025 : Rat) / 157168403297040627951581392508429403547334828365691)
def q11EdgeS003G026082P03LogH4 : Rat := ((42163840178888487489149108 : Rat) / 374215241990038668046503291)
def q11EdgeS003G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P03LogP1 : Rat := ((64929871851329868590601 : Rat) / 3779951939293319879257609)
def q11EdgeS003G026082P03LogP2 : Rat := ((4215888258630118816831894639431967090145541201 : Rat) / 14288036663367329813780126591675400322484984396881)
def q11EdgeS003G026082P03LogP3 : Rat := ((273737084372379848703804282216928981356653305183221957842938246851801 : Rat) / 54008091894389393787777894180213364438051337530397846306544057242895117529)
def q11EdgeS003G026082P03LogP4 : Rat := ((17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401 : Rat) / 204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161)
def q11EdgeS003G026082P03LogP5 : Rat := ((1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001 : Rat) / 771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049)
def q11EdgeS003G026082P03LogP6 : Rat := ((74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601 : Rat) / 2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841)
theorem q11EdgeS003G026082P03LogH6_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 6 0 = q11EdgeS003G026082P03LogH6 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P03LogH5_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 5 1 = q11EdgeS003G026082P03LogH5 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3779951939293319879257609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH6)) = q11EdgeS003G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 5 0 q11EdgeS003G026082P03LogH6 q11EdgeS003G026082P03LogH5 q11EdgeS003G026082P03LogH6_exact hBridge32
theorem q11EdgeS003G026082P03LogH4_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 4 2 = q11EdgeS003G026082P03LogH4 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH4 = N3.frac (42163840178888487489149108) (374215241990038668046503291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41579471332226518671833699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (1 : Int) * (41579471332226518671833699 : Int) = (64929871851329868590601 : Int) * 3779951939293319879257609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH5) = N3.frac (64929871851329868590601) (41579471332226518671833699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41579471332226518671833699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374215241990038668046503291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41579471332226518671833699 + (64929871851329868590601 : Int) * 9) * (374215241990038668046503291 : Int) = (42163840178888487489149108 : Int) * 9 * 41579471332226518671833699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH5)) = N3.frac (42163840178888487489149108) (374215241990038668046503291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374215241990038668046503291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374215241990038668046503291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42163840178888487489149108 : Int) * 374215241990038668046503291 = (42163840178888487489149108 : Int) * 374215241990038668046503291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH5)) = q11EdgeS003G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 4 1 q11EdgeS003G026082P03LogH5 q11EdgeS003G026082P03LogH4 q11EdgeS003G026082P03LogH5_exact hBridge32
theorem q11EdgeS003G026082P03LogH3_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 3 3 = q11EdgeS003G026082P03LogH3 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH3 = N3.frac (22756817124609395747746018432567315491186830629025) (157168403297040627951581392508429403547334828365691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH4 = N3.frac (42163840178888487489149108) (374215241990038668046503291) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374215241990038668046503291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (42163840178888487489149108 : Int) * (157168403297040627951581392508429403547334828365691 : Int) = (304188082175020326091533788505972127281855148212 : Int) * 3779951939293319879257609 * 374215241990038668046503291 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH4) = N3.frac (304188082175020326091533788505972127281855148212) (157168403297040627951581392508429403547334828365691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157168403297040627951581392508429403547334828365691 + (304188082175020326091533788505972127281855148212 : Int) * 7) * (157168403297040627951581392508429403547334828365691 : Int) = (22756817124609395747746018432567315491186830629025 : Int) * 7 * 157168403297040627951581392508429403547334828365691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH4)) = N3.frac (22756817124609395747746018432567315491186830629025) (157168403297040627951581392508429403547334828365691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22756817124609395747746018432567315491186830629025 : Int) * 157168403297040627951581392508429403547334828365691 = (22756817124609395747746018432567315491186830629025 : Int) * 157168403297040627951581392508429403547334828365691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH4)) = q11EdgeS003G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 3 2 q11EdgeS003G026082P03LogH4 q11EdgeS003G026082P03LogH3 q11EdgeS003G026082P03LogH4_exact hBridge32
theorem q11EdgeS003G026082P03LogH2_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 2 4 = q11EdgeS003G026082P03LogH2 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH2 = N3.frac (601476996936508517283172600490797163325548254735179163796642847547010262944) (2970445054191416658327784179911735044092823564171881546859923148359231464095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH3 = N3.frac (22756817124609395747746018432567315491186830629025) (157168403297040627951581392508429403547334828365691) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157168403297040627951581392508429403547334828365691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (594089010838283331665556835982347008818564712834376309371984629671846292819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (22756817124609395747746018432567315491186830629025 : Int) * (594089010838283331665556835982347008818564712834376309371984629671846292819 : Int) = (1477597219645037123523152901690030901396708380160570884931643575032794025 : Int) * 3779951939293319879257609 * 157168403297040627951581392508429403547334828365691 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH3) = N3.frac (1477597219645037123523152901690030901396708380160570884931643575032794025) (594089010838283331665556835982347008818564712834376309371984629671846292819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (594089010838283331665556835982347008818564712834376309371984629671846292819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2970445054191416658327784179911735044092823564171881546859923148359231464095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 594089010838283331665556835982347008818564712834376309371984629671846292819 + (1477597219645037123523152901690030901396708380160570884931643575032794025 : Int) * 5) * (2970445054191416658327784179911735044092823564171881546859923148359231464095 : Int) = (601476996936508517283172600490797163325548254735179163796642847547010262944 : Int) * 5 * 594089010838283331665556835982347008818564712834376309371984629671846292819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH3)) = N3.frac (601476996936508517283172600490797163325548254735179163796642847547010262944) (2970445054191416658327784179911735044092823564171881546859923148359231464095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2970445054191416658327784179911735044092823564171881546859923148359231464095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2970445054191416658327784179911735044092823564171881546859923148359231464095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601476996936508517283172600490797163325548254735179163796642847547010262944 : Int) * 2970445054191416658327784179911735044092823564171881546859923148359231464095 = (601476996936508517283172600490797163325548254735179163796642847547010262944 : Int) * 2970445054191416658327784179911735044092823564171881546859923148359231464095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH3)) = q11EdgeS003G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 2 3 q11EdgeS003G026082P03LogH3 q11EdgeS003G026082P03LogH2 q11EdgeS003G026082P03LogH3_exact hBridge32
theorem q11EdgeS003G026082P03LogH1_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 1 5 = q11EdgeS003G026082P03LogH1 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH1 = N3.frac (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887) (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH2 = N3.frac (601476996936508517283172600490797163325548254735179163796642847547010262944) (2970445054191416658327784179911735044092823564171881546859923148359231464095) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2970445054191416658327784179911735044092823564171881546859923148359231464095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (601476996936508517283172600490797163325548254735179163796642847547010262944 : Int) * (11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855 : Int) = (39053824332610225979824783687859911914899884475409054455766467590497926371431433574872619696989344 : Int) * 3779951939293319879257609 * 2970445054191416658327784179911735044092823564171881546859923148359231464095 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH2) = N3.frac (39053824332610225979824783687859911914899884475409054455766467590497926371431433574872619696989344) (11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855 + (39053824332610225979824783687859911914899884475409054455766467590497926371431433574872619696989344 : Int) * 3) * (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 : Int) = (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887 : Int) * 3 * 11228139543155096059439796465455374380697905435992643407916439082101501362486770894112011502739048855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH2)) = N3.frac (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887) (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887 : Int) * 33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 = (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887 : Int) * 33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH2)) = q11EdgeS003G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 1 4 q11EdgeS003G026082P03LogH2 q11EdgeS003G026082P03LogH1 q11EdgeS003G026082P03LogH2_exact hBridge32
theorem q11EdgeS003G026082P03LogH0_exact : hsum (q11EdgeS003G026082P03LogY ^ 2) 0 6 = q11EdgeS003G026082P03LogH0 := by
  have hBridge1 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt2 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge6 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge8 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P03LogH0 = N3.frac (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724) (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P03LogH1 = N3.frac (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887) (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565) := rfl
  have hInt19 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64929871851329868590601 : Int) * (11345301016152926737379270816518954116442605089418870571283738484872995141601065194836629361830016887 : Int) * (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) = (245549647031190690844256681592780111340601826105320390545121244265494359690659360043894718380942660569370743191216906493029 : Int) * 3779951939293319879257609 * 33684418629465288178319389396366123142093716307977930223749317246304504087460312682336034508217146565 := rfl
  have hBridge23 : ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH1) = N3.frac (245549647031190690844256681592780111340601826105320390545121244265494359690659360043894718380942660569370743191216906493029) (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 + (245549647031190690844256681592780111340601826105320390545121244265494359690659360043894718380942660569370743191216906493029 : Int) * 1) * (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) = (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724 : Int) * 1 * 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH1)) = N3.frac (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724) (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724 : Int) * 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 = (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724 : Int) * 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P03LogY ^ 2) * q11EdgeS003G026082P03LogH1)) = q11EdgeS003G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 0 5 q11EdgeS003G026082P03LogH1 q11EdgeS003G026082P03LogH0 q11EdgeS003G026082P03LogH1_exact hBridge32
theorem q11EdgeS003G026082P03LogP0_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P03LogP0 := by
  have hBridge1 : q11EdgeS003G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P03LogP1_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P03LogP1 := by
  have hBridge1 : q11EdgeS003G026082P03LogP1 = N3.frac (64929871851329868590601) (3779951939293319879257609) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (64929871851329868590601 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP0 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64929871851329868590601 : Int) * 3779951939293319879257609 = (64929871851329868590601 : Int) * 3779951939293319879257609 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP0 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 0 q11EdgeS003G026082P03LogP0 q11EdgeS003G026082P03LogP1 q11EdgeS003G026082P03LogP0_exact hBridge19
theorem q11EdgeS003G026082P03LogP2_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P03LogP2 := by
  have hBridge1 : q11EdgeS003G026082P03LogP2 = N3.frac (4215888258630118816831894639431967090145541201) (14288036663367329813780126591675400322484984396881) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP1 = N3.frac (64929871851329868590601) (3779951939293319879257609) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14288036663367329813780126591675400322484984396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64929871851329868590601 : Int) * (64929871851329868590601 : Int) * (14288036663367329813780126591675400322484984396881 : Int) = (4215888258630118816831894639431967090145541201 : Int) * 3779951939293319879257609 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP1 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (4215888258630118816831894639431967090145541201) (14288036663367329813780126591675400322484984396881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14288036663367329813780126591675400322484984396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14288036663367329813780126591675400322484984396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4215888258630118816831894639431967090145541201 : Int) * 14288036663367329813780126591675400322484984396881 = (4215888258630118816831894639431967090145541201 : Int) * 14288036663367329813780126591675400322484984396881 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP1 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 1 q11EdgeS003G026082P03LogP1 q11EdgeS003G026082P03LogP2 q11EdgeS003G026082P03LogP1_exact hBridge19
theorem q11EdgeS003G026082P03LogP3_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P03LogP3 := by
  have hBridge1 : q11EdgeS003G026082P03LogP3 = N3.frac (273737084372379848703804282216928981356653305183221957842938246851801) (54008091894389393787777894180213364438051337530397846306544057242895117529) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP2 = N3.frac (4215888258630118816831894639431967090145541201) (14288036663367329813780126591675400322484984396881) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (14288036663367329813780126591675400322484984396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54008091894389393787777894180213364438051337530397846306544057242895117529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4215888258630118816831894639431967090145541201 : Int) * (64929871851329868590601 : Int) * (54008091894389393787777894180213364438051337530397846306544057242895117529 : Int) = (273737084372379848703804282216928981356653305183221957842938246851801 : Int) * 14288036663367329813780126591675400322484984396881 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP2 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (273737084372379848703804282216928981356653305183221957842938246851801) (54008091894389393787777894180213364438051337530397846306544057242895117529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54008091894389393787777894180213364438051337530397846306544057242895117529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54008091894389393787777894180213364438051337530397846306544057242895117529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273737084372379848703804282216928981356653305183221957842938246851801 : Int) * 54008091894389393787777894180213364438051337530397846306544057242895117529 = (273737084372379848703804282216928981356653305183221957842938246851801 : Int) * 54008091894389393787777894180213364438051337530397846306544057242895117529 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP2 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 2 q11EdgeS003G026082P03LogP2 q11EdgeS003G026082P03LogP3 q11EdgeS003G026082P03LogP2_exact hBridge19
theorem q11EdgeS003G026082P03LogP4_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P03LogP4 := by
  have hBridge1 : q11EdgeS003G026082P03LogP4 = N3.frac (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401) (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP3 = N3.frac (273737084372379848703804282216928981356653305183221957842938246851801) (54008091894389393787777894180213364438051337530397846306544057242895117529) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (54008091894389393787777894180213364438051337530397846306544057242895117529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273737084372379848703804282216928981356653305183221957842938246851801 : Int) * (64929871851329868590601 : Int) * (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 : Int) = (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401 : Int) * 54008091894389393787777894180213364438051337530397846306544057242895117529 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP3 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401) (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401 : Int) * 204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 = (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401 : Int) * 204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP3 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 3 q11EdgeS003G026082P03LogP3 q11EdgeS003G026082P03LogP4 q11EdgeS003G026082P03LogP3_exact hBridge19
theorem q11EdgeS003G026082P03LogP5_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P03LogP5 := by
  have hBridge1 : q11EdgeS003G026082P03LogP5 = N3.frac (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001) (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP4 = N3.frac (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401) (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17773713809255295606449924463874374477537314042604825628726282508699848996163332421188522401 : Int) * (64929871851329868590601 : Int) * (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 : Int) = (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001 : Int) * 204147991693729019262541753917370443285416462472593516507571619674572752045214016256582027322528161 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP4 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001) (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001 : Int) * 771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 = (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001 : Int) * 771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP4 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 4 q11EdgeS003G026082P03LogP4 q11EdgeS003G026082P03LogP5 q11EdgeS003G026082P03LogP4_exact hBridge19
theorem q11EdgeS003G026082P03LogP6_exact : (q11EdgeS003G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P03LogP6 := by
  have hBridge1 : q11EdgeS003G026082P03LogP6 = N3.frac (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601) (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841) := rfl
  have hBridge2 : q11EdgeS003G026082P03LogP5 = N3.frac (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001) (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049) := rfl
  have hBridge3 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hInt4 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge8 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge10 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge9.trans hBridge8
  have hInt11 : (771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154044959957158391393921499799088277937264029305899801824019207142453290453887142482190239731145741044735586553001 : Int) * (64929871851329868590601 : Int) * (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 : Int) = (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601 : Int) * 771669597105547564776301013769532508292694480853355198843005872529559576350651652798390945549441511275714672635141676027049 * 3779951939293319879257609 := rfl
  have hBridge15 : (q11EdgeS003G026082P03LogP5 * (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601) (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601 : Int) * 2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 = (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601 : Int) * 2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 := rfl
  have hBridge19 : (q11EdgeS003G026082P03LogP5 * (q11EdgeS003G026082P03LogY ^ 2)) = q11EdgeS003G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03LogY ^ 2) 5 q11EdgeS003G026082P03LogP5 q11EdgeS003G026082P03LogP6 q11EdgeS003G026082P03LogP5_exact hBridge19
def q11EdgeS003G026082P03LogPositive : QI := ⟨((1234369373577 : Rat) / 1099511627776), ((617184686797 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082P03LogPositive_exact : logPos q11EdgeS003G026082P03LogArgument q11EdgeS003G026082P03LogK = q11EdgeS003G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P03LogArgument q11EdgeS003G026082P03LogK q11EdgeS003G026082P03LogDown q11EdgeS003G026082P03LogUp q11EdgeS003G026082P03LogY q11EdgeS003G026082P03LogH0 q11EdgeS003G026082P03LogP6 q11EdgeS003G026082P03LogPositive
    q11EdgeS003G026082P03LogDown_exact q11EdgeS003G026082P03LogUp_exact q11EdgeS003G026082P03LogY_exact q11EdgeS003G026082P03LogH0_exact q11EdgeS003G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03LogDown = N3.frac (844698221827) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P03LogUp = N3.frac (211174555457) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P03LogY = N3.frac (-254813405949) (1944209849603) := rfl
  have hBridge7 : q11EdgeS003G026082P03LogH0 = N3.frac (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724) (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695) := rfl
  have hBridge8 : q11EdgeS003G026082P03LogP6 = N3.frac (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601) (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (844698221827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844698221826 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1944209849603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944209849602 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-254813405949 : Int) * 1 < (0 : Int) * 1944209849603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254813405948 rfl
  have hBridge16 : q11EdgeS003G026082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082P03LogY) = N3.frac (254813405949) (1944209849603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-254813405949) (1944209849603))
  have hInt18 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-254813405949 : Int) * (42687377487836306753540812438917068067438798273039856326910444233391271058976500263955396723600225780733677738124009087980724 : Int) * (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) = (-10877316048706236642450885333137043631413147413060825052485667079411056053304074082210572157760088880654146088540337241438997481298927076 : Int) * 1944209849603 * 42441827840805116062696555757324287956098196446934535936365322989125776699285840903911502005219283120164306994932792181487695 := rfl
  have hBridge22 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0) = N3.frac (-10877316048706236642450885333137043631413147413060825052485667079411056053304074082210572157760088880654146088540337241438997481298927076) (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10877316048706236642450885333137043631413147413060825052485667079411056053304074082210572157760088880654146088540337241438997481298927076 : Int) * (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) = (-21754632097412473284901770666274087262826294826121650104971334158822112106608148164421144315520177761308292177080674482877994962597854152 : Int) * 1 * 82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) = N3.frac (-21754632097412473284901770666274087262826294826121650104971334158822112106608148164421144315520177761308292177080674482877994962597854152) (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5671015141550359158407830803383915250534138394660873274692083838470991241093230164128466262388068134818162449428851407420121428984974685284213032935861676711123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254813405949 : Int) * (74931991360691403987747879562218557346039981395291928059525014701443930475813408325740688954818777026562783851827024394701798487656943601 : Int) * (5671015141550359158407830803383915250534138394660873274692083838470991241093230164128466262388068134818162449428851407420121428984974685284213032935861676711123 : Int) = (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 1944209849603 * 2916873990072809338182674113415502381885418819511373500158997300643298957388071997583764347983743926082726506134969859532243632660988425426723065841 := rfl
  have hBridge32 : ((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) = N3.frac (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349) (5671015141550359158407830803383915250534138394660873274692083838470991241093230164128466262388068134818162449428851407420121428984974685284213032935861676711123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1944209849603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-254813405949 : Int) * (-254813405949 : Int) * (3779951939293319879257609 : Int) = (64929871851329868590601 : Int) * 1944209849603 * 1944209849603 := rfl
  have hBridge37 : (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) = N3.frac (64929871851329868590601) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082P03LogY ^ 2) = (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogY) := pow_two q11EdgeS003G026082P03LogY
  have hBridge39 : (q11EdgeS003G026082P03LogY ^ 2) = N3.frac (64929871851329868590601) (3779951939293319879257609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3779951939293319879257609 - (64929871851329868590601 : Int) * 1) * (3779951939293319879257609 : Int) = (3715022067441990010667008 : Int) * 1 * 3779951939293319879257609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2)) = N3.frac (3715022067441990010667008) (3779951939293319879257609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5671015141550359158407830803383915250534138394660873274692083838470991241093230164128466262388068134818162449428851407420121428984974685284213032935861676711123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3779951939293319879257609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5573601657907851177797662177504070302556236929414937521880203817033116189506129940118767470999541245832436071836270990491907346086910361799428624656831271141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3715022067441990010667008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 3779951939293319879257609 * (5573601657907851177797662177504070302556236929414937521880203817033116189506129940118767470999541245832436071836270990491907346086910361799428624656831271141376 : Int) = (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 5671015141550359158407830803383915250534138394660873274692083838470991241093230164128466262388068134818162449428851407420121428984974685284213032935861676711123 * (3715022067441990010667008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))) = N3.frac (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349) (5573601657907851177797662177504070302556236929414937521880203817033116189506129940118767470999541245832436071836270990491907346086910361799428624656831271141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5573601657907851177797662177504070302556236929414937521880203817033116189506129940118767470999541245832436071836270990491907346086910361799428624656831271141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * (2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 : Int) = (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 1 * 5573601657907851177797662177504070302556236929414937521880203817033116189506129940118767470999541245832436071836270990491907346086910361799428624656831271141376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2)))) = N3.frac (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349) (2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G026082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G026082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((211174555457 : Int) * 1099511627776 - (844698221827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (844698221827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (844698221827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (844698221827 : Int) = (1 : Int) * 1099511627776 * (844698221827 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) / q11EdgeS003G026082P03LogDown) = N3.frac (1) (844698221827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21754632097412473284901770666274087262826294826121650104971334158822112106608148164421144315520177761308292177080674482877994962597854152 : Int) * 2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 - (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085) * (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) = (-40409469156534733139948849898275907831294968074833004822519996349084485743090644153933042230206405162094009454994394050767960473137915230706781282277507109637803 : Int) * 82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 * 2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) = N3.frac (-40409469156534733139948849898275907831294968074833004822519996349084485743090644153933042230206405162094009454994394050767960473137915230706781282277507109637803) (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40409469156534733139948849898275907831294968074833004822519996349084485743090644153933042230206405162094009454994394050767960473137915230706781282277507109637803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) * (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Int) = (16410205455239656308750684117055406572573153419583775419553026682845364147056363121674132720311422819090211749434597155640585414517915626203378573457164542233723959969850195781 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogK : Rat) * L2.lo)) = N3.frac (16410205455239656308750684117055406572573153419583775419553026682845364147056363121674132720311422819090211749434597155640585414517915626203378573457164542233723959969850195781) (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21754632097412473284901770666274087262826294826121650104971334158822112106608148164421144315520177761308292177080674482877994962597854152 : Int) * 2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 + (19093675933158819605644757857151557656077621846862929501994651407239225292795574741684258600751177550197257797771141432415875382835723035650210882349 : Int) * 82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085) * (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) = (-40409469154434428787301379741654984467008296732664466419365074103865074088294329371725529008621136716011379924472695693013134915572168938594851748355983912579413 : Int) * 82515819723248132926688230187573557652824738780794143083227423387152744720969086501301166887989215356090123879267004770263045776745135085 * 2786800828953925588898831088752035151278118464707468760940101908516558094753064970059383735499770622916218035918135495245953673043455180899714312328415635570688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) = N3.frac (-40409469154434428787301379741654984467008296732664466419365074103865074088294329371725529008621136716011379924472695693013134915572168938594851748355983912579413) (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844698221827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40409469154434428787301379741654984467008296732664466419365074103865074088294329371725529008621136716011379924472695693013134915572168938594851748355983912579413 : Int) * 844698221827 + (1 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) * (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) = (-40409469154252974580779020700726632869315497564299280998522448180050261216830308080137331186182693926517337415593280357850234211346809181831474456827189196337493 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 * 844698221827 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) / q11EdgeS003G026082P03LogDown)) = N3.frac (-40409469154252974580779020700726632869315497564299280998522448180050261216830308080137331186182693926517337415593280357850234211346809181831474456827189196337493) (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40409469154252974580779020700726632869315497564299280998522448180050261216830308080137331186182693926517337415593280357850234211346809181831474456827189196337493 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840) * (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Int) = (16410205455457261762191958501433287315290738213656541503331230761534180798397205109639958033349919635943086910634747498719056621730564108845777572622232022626111214146574221499 : Int) * 153274045592465907389435709881361933320296515558910781851705604968410695211418573353266105452487384260391991975497452238527452017390034949484287178062859956387840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) / q11EdgeS003G026082P03LogDown)) + ((q11EdgeS003G026082P03LogK : Rat) * L2.hi)) = N3.frac (16410205455457261762191958501433287315290738213656541503331230761534180798397205109639958033349919635943086910634747498719056621730564108845777572622232022626111214146574221499) (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1234369373577 : Int) * 14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 ≤ (16410205455239656308750684117055406572573153419583775419553026682845364147056363121674132720311422819090211749434597155640585414517915626203378573457164542233723959969850195781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3742975689077968723299531297705967436750906654038478440667032094323973187674202256771830663215922482201469799289779722960553426455488259594652007767825500702652646039597613056 rfl
  have hInt115 : (16410205455239656308750684117055406572573153419583775419553026682845364147056363121674132720311422819090211749434597155640585414517915626203378573457164542233723959969850195781 : Int) * 1099511627776 < ((1234369373577 : Int)+1) * 14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10874376376243563277188340814698086567946560726381327262658774043563094150450890569429236827598990720121680070199647103376064235725415647178370374783640483297347353960402386943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogK : Rat) * L2.lo))) = N3.frac (1234369373577) 1099511627776 := root129_rdn_cert (1234369373577 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1234369373594 : Int)-1) * 14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 < (16410205455457261762191958501433287315290738213656541503331230761534180798397205109639958033349919635943086910634747498719056621730564108845777572622232022626111214146574221499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9125068970083635906669538013856618151844221933179541896517321971113522956385110035777142460276629241926773341593682445501595757801631036882904170061042795107540934365464756223 rfl
  have hInt119 : (16410205455457261762191958501433287315290738213656541503331230761534180798397205109639958033349919635943086910634747498719056621730564108845777572622232022626111214146574221499 : Int) * 1099511627776 ≤ (1234369373594 : Int) * 14617352065321532000487872112404054004697467380419805703325806137887067338125092826201067490814913202323149869489426826336617662180903906773022382551465984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5492283095237896093818334098547435852853245447240263806808484166773544381739982790423925030538283960396376527895744380835021904379272869890118212490423188892459065634535243776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) / q11EdgeS003G026082P03LogDown)) + ((q11EdgeS003G026082P03LogK : Rat) * L2.hi))) = N3.frac (1234369373594) 1099511627776 := root129_rup_cert (1234369373594 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082P03LogPositive.lo = N3.frac (1234369373577) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G026082P03LogPositive.hi = N3.frac (617184686797) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1234369373577 : Int) * 1099511627776 = (1234369373577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogK : Rat) * L2.lo))) = q11EdgeS003G026082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1234369373594 : Int) * 549755813888 = (617184686797 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082P03LogY * q11EdgeS003G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P03LogY) * q11EdgeS003G026082P03LogP6) / ((1 : Rat) - (q11EdgeS003G026082P03LogY ^ 2))))) + ((q11EdgeS003G026082P03LogUp - q11EdgeS003G026082P03LogDown) / q11EdgeS003G026082P03LogDown)) + ((q11EdgeS003G026082P03LogK : Rat) * L2.hi))) = q11EdgeS003G026082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082P03LogValue : QI := ⟨((1234369373577 : Rat) / 1099511627776), ((617184686797 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082P03LogValue_exact : logI q11EdgeS003G026082P03LogArgument = q11EdgeS003G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P03LogArgument q11EdgeS003G026082P03LogK q11EdgeS003G026082P03LogPositive q11EdgeS003G026082P03LogValue q11EdgeS003G026082P03LogK_exact q11EdgeS003G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03LogArgument = N3.frac (19779198603639209604030548529684724455841) (6436458101490918548204896913125126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6436458101490918548204896913125126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6436458101490918548204896913125126562499 rfl
  have hInt7 : (0 : Int) * 6436458101490918548204896913125126562500 < (19779198603639209604030548529684724455841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19779198603639209604030548529684724455840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P03LogPositive.lo = N3.frac (1234369373577) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082P03LogPositive.hi = N3.frac (617184686797) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082P03LogValue.lo = N3.frac (1234369373577) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082P03LogValue.hi = N3.frac (617184686797) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1234369373577 : Int) * 1099511627776 = (1234369373577 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082P03LogPositive.lo = q11EdgeS003G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (617184686797 : Int) * 549755813888 = (617184686797 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082P03LogPositive.hi = q11EdgeS003G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P03AtanMagnitude : Rat := ((137541986344491927471 : Rat) / 29349626846875000000)
def q11EdgeS003G026082P03AtanReduced : Rat := ((29349626846875000000 : Rat) / 137541986344491927471)
def q11EdgeS003G026082P03AtanRatio : Rat := ((-20143478956991927471 : Rat) / 579517572224842709884)
def q11EdgeS003G026082P03AtanDown : Rat := ((-38217977157 : Rat) / 1099511627776)
def q11EdgeS003G026082P03AtanUp : Rat := ((-9554494289 : Rat) / 274877906944)
def q11EdgeS003G026082P03AtanIndex : Nat := 1
theorem q11EdgeS003G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P03AtanArgument = q11EdgeS003G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P03AtanArgument = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29349626846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29349626846874999999 rfl
  have hInt5 : (0 : Int) * 29349626846875000000 ≤ (137541986344491927471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137541986344491927471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P03AtanMagnitude = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hInt8 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (137541986344491927471 : Int) * 29349626846875000000 = (137541986344491927471 : Int) * 29349626846875000000 := rfl
  have hBridge11 : q11EdgeS003G026082P03AtanArgument = q11EdgeS003G026082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P03AtanMagnitude = q11EdgeS003G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P03AtanMagnitude = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29349626846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29349626846874999999 rfl
  have hInt5 : (1 : Int) * 29349626846875000000 < (137541986344491927471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108192359497616927470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29349626846875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29349626846875000000 * (137541986344491927471 : Int) = (29349626846875000000 : Int) * 1 * (137541986344491927471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P03AtanMagnitude) = N3.frac (29349626846875000000) (137541986344491927471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P03AtanReduced = N3.frac (29349626846875000000) (137541986344491927471) := rfl
  have hInt14 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29349626846875000000 : Int) * 137541986344491927471 = (29349626846875000000 : Int) * 137541986344491927471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P03AtanMagnitude) = q11EdgeS003G026082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P03AtanIndex_exact : atIdx q11EdgeS003G026082P03AtanReduced = q11EdgeS003G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P03AtanReduced = N3.frac (29349626846875000000) (137541986344491927471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (137541986344491927471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137541986344491927470 rfl
  have hInt12 : (1 : Int) * 137541986344491927471 ≤ (29349626846875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97255028430508072529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (137541986344491927471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137541986344491927470 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (29349626846875000000 : Int) * 8 < (3 : Int) * 137541986344491927471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177828944258475782412 rfl
  have hBridge25 : q11EdgeS003G026082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P03AtanIndex]
theorem q11EdgeS003G026082P03AtanRatio_exact : (q11EdgeS003G026082P03AtanReduced - (q11EdgeS003G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P03AtanReduced * ((q11EdgeS003G026082P03AtanIndex : Rat) / 4)) = q11EdgeS003G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P03AtanReduced = N3.frac (29349626846875000000) (137541986344491927471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (550167945377967709884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29349626846875000000 : Int) * 4 - (1 : Int) * 137541986344491927471) * (550167945377967709884 : Int) = (-20143478956991927471 : Int) * 137541986344491927471 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P03AtanReduced - ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20143478956991927471) (550167945377967709884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29349626846875000000 : Int) * (1 : Int) * (137541986344491927471 : Int) = (7337406711718750000 : Int) * 137541986344491927471 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P03AtanReduced * ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7337406711718750000) (137541986344491927471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 137541986344491927471 + (7337406711718750000 : Int) * 1) * (137541986344491927471 : Int) = (144879393056210677471 : Int) * 1 * 137541986344491927471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P03AtanReduced * ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (144879393056210677471) (137541986344491927471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (550167945377967709884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (137541986344491927471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579517572224842709884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144879393056210677471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20143478956991927471 : Int) * 137541986344491927471 * (579517572224842709884 : Int) = (-20143478956991927471 : Int) * 550167945377967709884 * (144879393056210677471 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P03AtanReduced - ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P03AtanReduced * ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20143478956991927471) (579517572224842709884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P03AtanRatio = N3.frac (-20143478956991927471) (579517572224842709884) := rfl
  have hInt35 : (579517572224842709884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (579517572224842709884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20143478956991927471 : Int) * 579517572224842709884 = (-20143478956991927471 : Int) * 579517572224842709884 := rfl
  have hBridge38 : ((q11EdgeS003G026082P03AtanReduced - ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P03AtanReduced * ((q11EdgeS003G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P03AtanDown_exact : rdn q11EdgeS003G026082P03AtanRatio = q11EdgeS003G026082P03AtanDown := by
  have hBridge1 : q11EdgeS003G026082P03AtanRatio = N3.frac (-20143478956991927471) (579517572224842709884) := rfl
  have hInt2 : 0 < (579517572224842709884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38217977157 : Int) * 579517572224842709884 ≤ (-20143478956991927471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295339484133749085292 rfl
  have hInt4 : (-20143478956991927471 : Int) * 1099511627776 < ((-38217977157 : Int)+1) * 579517572224842709884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284178088091093624591 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P03AtanRatio) = N3.frac (-38217977157) 1099511627776 := root129_rdn_cert (-38217977157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38217977157 : Int) * 1099511627776 = (-38217977157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P03AtanRatio) = q11EdgeS003G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P03AtanUp_exact : rup q11EdgeS003G026082P03AtanRatio = q11EdgeS003G026082P03AtanUp := by
  have hBridge1 : q11EdgeS003G026082P03AtanRatio = N3.frac (-20143478956991927471) (579517572224842709884) := rfl
  have hInt2 : 0 < (579517572224842709884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38217977156 : Int)-1) * 579517572224842709884 < (-20143478956991927471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295339484133749085291 rfl
  have hInt4 : (-20143478956991927471 : Int) * 1099511627776 ≤ (-38217977156 : Int) * 579517572224842709884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284178088091093624592 rfl
  have hBridge5 : (rup q11EdgeS003G026082P03AtanRatio) = N3.frac (-38217977156) 1099511627776 := root129_rup_cert (-38217977156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P03AtanUp = N3.frac (-9554494289) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38217977156 : Int) * 274877906944 = (-9554494289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P03AtanRatio) = q11EdgeS003G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P03AtanH0 : Rat := ((993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G026082P03AtanH1 : Rat := ((821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G026082P03AtanH2 : Rat := ((135929926289072761534515819882794844602036393591175233241350504273994860357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082P03AtanH3 : Rat := ((16061425769325070643142838574024336080278444955671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082P03AtanH4 : Rat := ((13285038491759164157544095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P03AtanP1 : Rat := ((1460613777972973802649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082P03AtanP2 : Rat := ((2133392608404483611565095011187255199417201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082P03AtanP3 : Rat := ((3116062637661289870365273681899765598515489038959927865589965449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082P03AtanP4 : Rat := ((4551364021594886358103841007393877755177990175046729190969627295077197713730054674401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082P03AtanP5 : Rat := ((6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082P03AtanP6 : Rat := ((9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082P03AtanH6_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 6 0 = q11EdgeS003G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P03AtanH5_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 5 1 = q11EdgeS003G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1460613777972973802649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH6)) = q11EdgeS003G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 5 0 q11EdgeS003G026082P03AtanH6 q11EdgeS003G026082P03AtanH5 q11EdgeS003G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_300c7852c6fb8dd1 : q11EdgeS003G026082P03AtanH4 = N3.frac (13285038491759164157544095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanH4_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 4 2 = q11EdgeS003G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH4 = N3.frac (13285038491759164157544095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_300c7852c6fb8dd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1460613777972973802649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1460613777972973802649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH5) = N3.frac (-1460613777972973802649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1460613777972973802649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285038491759164157544095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH5)) = N3.frac (13285038491759164157544095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285038491759164157544095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285038491759164157544095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH5)) = q11EdgeS003G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 4 1 q11EdgeS003G026082P03AtanH5 q11EdgeS003G026082P03AtanH4 q11EdgeS003G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7f705d044fbea49c : q11EdgeS003G026082P03AtanH3 = N3.frac (16061425769325070643142838574024336080278444955671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanH3_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 3 3 = q11EdgeS003G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH3 = N3.frac (16061425769325070643142838574024336080278444955671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f705d044fbea49c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH4 = N3.frac (13285038491759164157544095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_300c7852c6fb8dd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1460613777972973802649 : Int) * (13285038491759164157544095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2156034473551636728242083693539590848116145295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH4) = N3.frac (-2156034473551636728242083693539590848116145295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2156034473551636728242083693539590848116145295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061425769325070643142838574024336080278444955671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH4)) = N3.frac (16061425769325070643142838574024336080278444955671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061425769325070643142838574024336080278444955671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061425769325070643142838574024336080278444955671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH4)) = q11EdgeS003G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 3 2 q11EdgeS003G026082P03AtanH4 q11EdgeS003G026082P03AtanH3 q11EdgeS003G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e111808735c5643b : q11EdgeS003G026082P03AtanH2 = N3.frac (135929926289072761534515819882794844602036393591175233241350504273994860357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanH2_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 2 4 = q11EdgeS003G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH2 = N3.frac (135929926289072761534515819882794844602036393591175233241350504273994860357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e111808735c5643b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH3 = N3.frac (16061425769325070643142838574024336080278444955671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f705d044fbea49c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1460613777972973802649 : Int) * (16061425769325070643142838574024336080278444955671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-23459539772566368679617534881976223335973293649485306802634645107372479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH3) = N3.frac (-23459539772566368679617534881976223335973293649485306802634645107372479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-23459539772566368679617534881976223335973293649485306802634645107372479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135929926289072761534515819882794844602036393591175233241350504273994860357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH3)) = N3.frac (135929926289072761534515819882794844602036393591175233241350504273994860357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135929926289072761534515819882794844602036393591175233241350504273994860357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135929926289072761534515819882794844602036393591175233241350504273994860357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH3)) = q11EdgeS003G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 2 3 q11EdgeS003G026082P03AtanH3 q11EdgeS003G026082P03AtanH2 q11EdgeS003G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1ddce21b46d1a50 : q11EdgeS003G026082P03AtanH1 = N3.frac (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanH1_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 1 5 = q11EdgeS003G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH1 = N3.frac (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1ddce21b46d1a50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH2 = N3.frac (135929926289072761534515819882794844602036393591175233241350504273994860357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e111808735c5643b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1460613777972973802649 : Int) * (135929926289072761534515819882794844602036393591175233241350504273994860357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-198541123176670417328026865551746109026719300177041432255000732404240585996347844672832031685693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH2) = N3.frac (-198541123176670417328026865551746109026719300177041432255000732404240585996347844672832031685693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-198541123176670417328026865551746109026719300177041432255000732404240585996347844672832031685693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH2)) = N3.frac (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH2)) = q11EdgeS003G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 1 4 q11EdgeS003G026082P03AtanH2 q11EdgeS003G026082P03AtanH1 q11EdgeS003G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27052472443c35a4 : q11EdgeS003G026082P03AtanH0 = N3.frac (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanH0_exact : hsum (-q11EdgeS003G026082P03AtanDown ^ 2) 0 6 = q11EdgeS003G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge8 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (-1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P03AtanH0 = N3.frac (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27052472443c35a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P03AtanH1 = N3.frac (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1ddce21b46d1a50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1460613777972973802649 : Int) * (821759385460020370470099276278622325794961083206780192132846016814341872667557568224821907375524681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-400091026860503196647604116502526433409752213755432778483536975032529137720279176659817851951644495147365215168040893323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH1) = N3.frac (-400091026860503196647604116502526433409752213755432778483536975032529137720279176659817851951644495147365215168040893323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-400091026860503196647604116502526433409752213755432778483536975032529137720279176659817851951644495147365215168040893323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH1)) = N3.frac (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P03AtanDown ^ 2)) * q11EdgeS003G026082P03AtanH1)) = q11EdgeS003G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P03AtanDown ^ 2) 0 5 q11EdgeS003G026082P03AtanH1 q11EdgeS003G026082P03AtanH0 q11EdgeS003G026082P03AtanH1_exact hBridge33
theorem q11EdgeS003G026082P03AtanP0_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d899322f0a5c08a0 : q11EdgeS003G026082P03AtanP1 = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP1_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP1 = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d899322f0a5c08a0
  have hBridge2 : q11EdgeS003G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP0 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460613777972973802649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1460613777972973802649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP0 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 0 q11EdgeS003G026082P03AtanP0 q11EdgeS003G026082P03AtanP1 q11EdgeS003G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e67935ef61ba236e : q11EdgeS003G026082P03AtanP2 = N3.frac (2133392608404483611565095011187255199417201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP2_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP2 = N3.frac (2133392608404483611565095011187255199417201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67935ef61ba236e
  have hBridge2 : q11EdgeS003G026082P03AtanP1 = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d899322f0a5c08a0
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460613777972973802649 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2133392608404483611565095011187255199417201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP1 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (2133392608404483611565095011187255199417201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2133392608404483611565095011187255199417201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2133392608404483611565095011187255199417201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP1 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 1 q11EdgeS003G026082P03AtanP1 q11EdgeS003G026082P03AtanP2 q11EdgeS003G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99f6f6e1e9e3cdbb : q11EdgeS003G026082P03AtanP3 = N3.frac (3116062637661289870365273681899765598515489038959927865589965449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP3_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP3 = N3.frac (3116062637661289870365273681899765598515489038959927865589965449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99f6f6e1e9e3cdbb
  have hBridge2 : q11EdgeS003G026082P03AtanP2 = N3.frac (2133392608404483611565095011187255199417201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67935ef61ba236e
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2133392608404483611565095011187255199417201 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3116062637661289870365273681899765598515489038959927865589965449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP2 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (3116062637661289870365273681899765598515489038959927865589965449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3116062637661289870365273681899765598515489038959927865589965449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3116062637661289870365273681899765598515489038959927865589965449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP2 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 2 q11EdgeS003G026082P03AtanP2 q11EdgeS003G026082P03AtanP3 q11EdgeS003G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e97a29b024a14afc : q11EdgeS003G026082P03AtanP4 = N3.frac (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP4_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP4 = N3.frac (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e97a29b024a14afc
  have hBridge2 : q11EdgeS003G026082P03AtanP3 = N3.frac (3116062637661289870365273681899765598515489038959927865589965449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99f6f6e1e9e3cdbb
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3116062637661289870365273681899765598515489038959927865589965449 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP3 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP3 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 3 q11EdgeS003G026082P03AtanP3 q11EdgeS003G026082P03AtanP4 q11EdgeS003G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f97a421978c17514 : q11EdgeS003G026082P03AtanP5 = N3.frac (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP5_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP5 = N3.frac (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f97a421978c17514
  have hBridge2 : q11EdgeS003G026082P03AtanP4 = N3.frac (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e97a29b024a14afc
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4551364021594886358103841007393877755177990175046729190969627295077197713730054674401 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP4 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP4 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 4 q11EdgeS003G026082P03AtanP4 q11EdgeS003G026082P03AtanP5 q11EdgeS003G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65dd8e7f140c191f : q11EdgeS003G026082P03AtanP6 = N3.frac (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanP6_exact : (q11EdgeS003G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P03AtanP6 = N3.frac (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65dd8e7f140c191f
  have hBridge2 : q11EdgeS003G026082P03AtanP5 = N3.frac (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f97a421978c17514
  have hBridge3 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38217977157 : Int) * (-38217977157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460613777972973802649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P03AtanDown ^ 2) = (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanDown) := pow_two q11EdgeS003G026082P03AtanDown
  have hBridge10 : (q11EdgeS003G026082P03AtanDown ^ 2) = N3.frac (1460613777972973802649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6647784998511974486726847705634365656843729701621275225562678867952428839980544973932090037007618526288249 : Int) * (1460613777972973802649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P03AtanP5 * (q11EdgeS003G026082P03AtanDown ^ 2)) = N3.frac (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P03AtanP5 * (q11EdgeS003G026082P03AtanDown ^ 2)) = q11EdgeS003G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P03AtanDown ^ 2) 5 q11EdgeS003G026082P03AtanP5 q11EdgeS003G026082P03AtanP6 q11EdgeS003G026082P03AtanP5_exact hBridge19
def q11EdgeS003G026082P03AtanSeries : QI := ⟨((-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837 : Rat) / (5005 * 2 ^ 520)), ((-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082P03AtanShifted : QI := ⟨((344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P03AtanPositive : QI := ⟨((2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P03AtanValue : QI := ⟨((1495954534273 : Rat) / 1099511627776), ((1495954534275 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ba68a2486f714ed : q11EdgeS003G026082P03AtanSeries.lo = N3.frac (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b56f395346b5d1f0 : q11EdgeS003G026082P03AtanSeries.hi = N3.frac (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanSeries_exact : atser q11EdgeS003G026082P03AtanRatio = q11EdgeS003G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P03AtanRatio q11EdgeS003G026082P03AtanDown q11EdgeS003G026082P03AtanUp q11EdgeS003G026082P03AtanH0 q11EdgeS003G026082P03AtanP6 q11EdgeS003G026082P03AtanSeries
    q11EdgeS003G026082P03AtanDown_exact q11EdgeS003G026082P03AtanUp_exact q11EdgeS003G026082P03AtanH0_exact q11EdgeS003G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03AtanDown = N3.frac (-38217977157) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P03AtanUp = N3.frac (-9554494289) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P03AtanH0 = N3.frac (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27052472443c35a4
  have hBridge7 : q11EdgeS003G026082P03AtanP6 = N3.frac (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65dd8e7f140c191f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38217977157 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38217977156 rfl
  have hBridge11 : q11EdgeS003G026082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-38217977157 : Int) * (993766112036599303820881277104657045183526978025495619661320315293116805338763580755753643160901420607675355994339744056437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-37979730569215454941388543467994770051143150918871632555819899886332375825769682175946917530642859768312985814263519359646135784809609 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) = N3.frac (-37979730569215454941388543467994770051143150918871632555819899886332375825769682175946917530642859768312985814263519359646135784809609) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P03AtanDown) = N3.frac (38217977157) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38217977157) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38217977157 : Int) * (9709846361828635083980910017542285992553375674206308149703989628214416213134621629764763336923837694652602897112732001013771601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) = N3.frac (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat)) = N3.frac (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-37979730569215454941388543467994770051143150918871632555819899886332375825769682175946917530642859768312985814263519359646135784809609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) - (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat))) = N3.frac (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-37979730569215454941388543467994770051143150918871632555819899886332375825769682175946917530642859768312985814263519359646135784809609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (371090686454346332388071195674503555344965983620056158970690011922863481531669412812187836494066323663008718572446412868607223889433318357 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-596890799792710546458472379005871447679253683930016968885112577782151688735573595348693355017045274721962932352454078492769966754911956619067178844354966219947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) + (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat))) = N3.frac (-596890799792710546458472379005871447679253683930016968885112577782151688735573595348693355017045274721962932352454078492769966754911956619067178844354966219947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9554494289 : Int) * 1099511627776 - (-38217977157 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G026082P03AtanUp - q11EdgeS003G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-596890799792710546458472379005871447679253683930016968885112577782151688735573595348693355017045274721962932352454078492769966754911956619067178844354966219947 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) + (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P03AtanUp - q11EdgeS003G026082P03AtanDown)) = N3.frac (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P03AtanSeries.lo = N3.frac (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba68a2486f714ed
  have hBridge53 : q11EdgeS003G026082P03AtanSeries.hi = N3.frac (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b56f395346b5d1f0
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) - (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat))) = q11EdgeS003G026082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P03AtanDown * q11EdgeS003G026082P03AtanH0) + (((-q11EdgeS003G026082P03AtanDown) * q11EdgeS003G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P03AtanUp - q11EdgeS003G026082P03AtanDown)) = q11EdgeS003G026082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2ef94f3eafd29183 : q11EdgeS003G026082P03AtanShifted.lo = N3.frac (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e6a0eb8f8c29510 : q11EdgeS003G026082P03AtanShifted.hi = N3.frac (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanShifted_exact : atanS q11EdgeS003G026082P03AtanReduced = q11EdgeS003G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P03AtanReduced q11EdgeS003G026082P03AtanRatio q11EdgeS003G026082P03AtanIndex q11EdgeS003G026082P03AtanSeries q11EdgeS003G026082P03AtanShifted
    q11EdgeS003G026082P03AtanIndex_exact q11EdgeS003G026082P03AtanRatio_exact q11EdgeS003G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P03AtanSeries.lo = N3.frac (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba68a2486f714ed
  have hBridge9 : q11EdgeS003G026082P03AtanSeries.hi = N3.frac (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b56f395346b5d1f0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-596890799792710546744212207575718123618068504599384706500736385169594931143004904529298235796430722587347566452885147713286680055695694527894741239218621354837 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P03AtanSeries.lo) = N3.frac (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-596890799777086194964140837887806553544138886569745235181074397172101608152648609795900428088343142676130155036799144702507326607320239500792340976396983889067 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P03AtanSeries.hi) = N3.frac (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P03AtanShifted.lo = N3.frac (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ef94f3eafd29183
  have hBridge21 : q11EdgeS003G026082P03AtanShifted.hi = N3.frac (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6a0eb8f8c29510
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P03AtanSeries.lo) = q11EdgeS003G026082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P03AtanSeries.hi) = q11EdgeS003G026082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_12d5ccffbaa7e62a : q11EdgeS003G026082P03AtanPositive.lo = N3.frac (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e326b5c2119e126 : q11EdgeS003G026082P03AtanPositive.hi = N3.frac (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P03AtanPositive_exact : atanP q11EdgeS003G026082P03AtanMagnitude = q11EdgeS003G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P03AtanMagnitude q11EdgeS003G026082P03AtanReduced q11EdgeS003G026082P03AtanShifted q11EdgeS003G026082P03AtanPositive
    q11EdgeS003G026082P03AtanReduced_exact q11EdgeS003G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03AtanMagnitude = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29349626846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29349626846874999999 rfl
  have hInt7 : (1 : Int) * 29349626846875000000 < (137541986344491927471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108192359497616927470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P03AtanShifted.lo = N3.frac (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ef94f3eafd29183
  have hBridge24 : q11EdgeS003G026082P03AtanShifted.hi = N3.frac (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6a0eb8f8c29510
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (344432440390062967780977277019350637226022017739745280962896638459148695908272715959275039240317489099083131924212580098529919547645579995931862558337024780682607638131392837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P03AtanShifted.hi) = N3.frac (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (344432440388572913477385579137950979814693317528311694425335649873227354339862263655710829174381128887511360071948501666595494051840810792595318920798093957542278943635521211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P03AtanShifted.lo) = N3.frac (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P03AtanPositive.lo = N3.frac (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d5ccffbaa7e62a
  have hBridge46 : q11EdgeS003G026082P03AtanPositive.hi = N3.frac (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e326b5c2119e126
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P03AtanShifted.hi) = q11EdgeS003G026082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P03AtanShifted.lo) = q11EdgeS003G026082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P03AtanValue_exact : atanI q11EdgeS003G026082P03AtanArgument = q11EdgeS003G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P03AtanArgument q11EdgeS003G026082P03AtanMagnitude q11EdgeS003G026082P03AtanPositive q11EdgeS003G026082P03AtanValue
    q11EdgeS003G026082P03AtanMagnitude_exact q11EdgeS003G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03AtanArgument = N3.frac (137541986344491927471) (29349626846875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29349626846875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29349626846874999999 rfl
  have hInt7 : (0 : Int) * 29349626846875000000 ≤ (137541986344491927471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137541986344491927471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P03AtanPositive.lo = N3.frac (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d5ccffbaa7e62a
  have hBridge10 : q11EdgeS003G026082P03AtanPositive.hi = N3.frac (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e326b5c2119e126
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1495954534273 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1606075530401804572306153572553021396335683845399150024662487641471834468204196155642550794103566987912279655066694145889489735550536024919505100501031095830328577462766665728 rfl
  have hInt13 : (2229053446105547802216019237187915857988359406030468781024634731171142099001138578775014510504114438843880959853326652613717771058991319493746334328175746790815716776551497403 : Int) * 1099511627776 < ((1495954534273 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32256468850214433635447870709191979348745498645403902473899688260280496896343459076525887105548042741739130339149669650623501350679614303685827557451592169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P03AtanPositive.lo) = N3.frac (1495954534273) 1099511627776 := root129_rdn_cert (1495954534273 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1495954534275 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1606075572973352803897379201216267665498248283243172053348668115788101432656848873561084535123130031573625833383745790821382976550541159595499728341625826179257458715938258943 rfl
  have hInt17 : (2229053446107037856527802595065575610429396113458213434440617866477286210205230967727239295395553497129048115111636306198922290481825307774783444150220755810072000111339782469 : Int) * 1099511627776 ≤ (1495954534275 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32256426278666202044222242045945710186181060801381873787719213944013532443690741157992146085984999080392952022098024718730260350674479627691199716856861820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G026082P03AtanPositive.hi) = N3.frac (1495954534275) 1099511627776 := root129_rup_cert (1495954534275 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P03AtanValue.lo = N3.frac (1495954534273) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P03AtanValue.hi = N3.frac (1495954534275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1495954534273 : Int) * 1099511627776 = (1495954534273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P03AtanPositive.lo) = q11EdgeS003G026082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1495954534275 : Int) * 1099511627776 = (1495954534275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P03AtanPositive.hi) = q11EdgeS003G026082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P03 : EV := ⟨⟨((-69908968595 : Rat) / 274877906944), ((-69908968591 : Rat) / 274877906944)⟩, ⟨((1234369373577 : Rat) / 2199023255552), ((617184686797 : Rat) / 1099511627776)⟩, ⟨((1495954534273 : Rat) / 1099511627776), ((1495954534275 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P03AtU_exact : edge q11EdgeS003G026082P03U q11EdgeS003G026082Y = q11EdgeS003G026082P03 := by
  refine q11Edge082_exact q11EdgeS003G026082P03U q11EdgeS003G026082Y q11EdgeS003G026082P03LogArgument q11EdgeS003G026082P03AtanArgument q11EdgeS003G026082P03LogValue q11EdgeS003G026082P03AtanValue q11EdgeS003G026082P03
    q11EdgeS003G026082P03LogArgument_exact q11EdgeS003G026082P03AtanArgument_exact q11EdgeS003G026082P03LogValue_exact q11EdgeS003G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P03U = N3.frac (137541986344491927471) (80227539545289051250) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (80227539545289051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80227539545289051249 rfl
  have hInt18 : (0 : Int) * 80227539545289051250 ≤ (137541986344491927471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137541986344491927471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P03LogValue.lo = N3.frac (1234369373577) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082P03LogValue.hi = N3.frac (617184686797) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1234369373577 : Int) * (2199023255552 : Int) = (1234369373577 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) = N3.frac (1234369373577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (617184686797 : Int) * (1099511627776 : Int) = (617184686797 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) = N3.frac (617184686797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P03AtanValue.lo = N3.frac (1495954534273) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P03AtanValue.hi = N3.frac (1495954534275) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1234369373577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-964653881975 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-964653881975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7056889007832334048985455001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (137541986344491927471 : Int) * (-964653881975 : Int) * (7056889007832334048985455001600 : Int) = (-5307216442470663099758011769409 : Int) * 80227539545289051250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (-5307216442470663099758011769409) (7056889007832334048985455001600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1495954534273 : Int) * (2205277814947604390307954688 : Int) = (1097642684020080702761171875 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.lo) = N3.frac (1097642684020080702761171875) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7056889007832334048985455001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7056889007832334048985455001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5307216442470663099758011769409 : Int) * 2205277814947604390307954688 + (1097642684020080702761171875 : Int) * 7056889007832334048985455001600) * (7056889007832334048985455001600 : Int) = (-1794759853606404850922261769409 : Int) * 7056889007832334048985455001600 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.lo)) = N3.frac (-1794759853606404850922261769409) (7056889007832334048985455001600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((617184686797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-482326940979 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-482326940979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (80227539545289051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (137541986344491927471 : Int) * (-482326940979 : Int) * (88211112597904175612318187520000 : Int) = (-66340205529714181863046965734109 : Int) * 80227539545289051250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (-66340205529714181863046965734109) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1495954534275 : Int) * (2205277814947604390307954688 : Int) = (1097642684021548184103515625 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.hi) = N3.frac (1097642684021548184103515625) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66340205529714181863046965734109 : Int) * 2205277814947604390307954688 + (1097642684021548184103515625 : Int) * 88211112597904175612318187520000) * (88211112597904175612318187520000 : Int) = (-22434498168852254498906340734109 : Int) * 88211112597904175612318187520000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.hi)) = N3.frac (-22434498168852254498906340734109) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7056889007832334048985455001600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-279635874380 : Int) * 7056889007832334048985455001600 ≤ (-1794759853606404850922261769409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2011738567494808356096747503616 rfl
  have hInt80 : (-1794759853606404850922261769409 : Int) * 1099511627776 < ((-279635874380 : Int)+1) * 7056889007832334048985455001600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045150440337525692888707497983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.lo))) = N3.frac (-279635874380) 1099511627776 := root129_rdn_cert (-279635874380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88211112597904175612318187520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-279635874364 : Int)-1) * 88211112597904175612318187520000 < (-22434498168852254498906340734109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51967168095175719419349529788415 rfl
  have hInt84 : (-22434498168852254498906340734109 : Int) * 1099511627776 ≤ (-279635874364 : Int) * 88211112597904175612318187520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36243944502728456192968657731584 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.hi))) = N3.frac (-279635874364) 1099511627776 := root129_rup_cert (-279635874364 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P03.g.lo = N3.frac (-69908968595) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-279635874380 : Int) * 274877906944 = (-69908968595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.lo))) = q11EdgeS003G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P03.g.hi = N3.frac (-69908968591) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-279635874364 : Int) * 274877906944 = (-69908968591 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P03AtanValue.hi))) = q11EdgeS003G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P03.l.lo = N3.frac (1234369373577) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1234369373577 : Int) * 2199023255552 = (1234369373577 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.lo) = q11EdgeS003G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P03.l.hi = N3.frac (617184686797) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (617184686797 : Int) * 1099511627776 = (617184686797 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P03LogValue.hi) = q11EdgeS003G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P03.a.lo = N3.frac (1495954534273) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1495954534273 : Int) * 1099511627776 = (1495954534273 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P03AtanValue.lo = q11EdgeS003G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P03.a.hi = N3.frac (1495954534275) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1495954534275 : Int) * 1099511627776 = (1495954534275 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P03AtanValue.hi = q11EdgeS003G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P03_exact : edge (q11EdgeS003G026082X - pinnedEdge 3) q11EdgeS003G026082Y = q11EdgeS003G026082P03 := by
  rw [q11EdgeS003G026082P03U_exact]
  exact q11EdgeS003G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
