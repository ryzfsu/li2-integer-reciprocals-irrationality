/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P06U : Rat := ((6986630550797374917801 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082P06LogArgument : Rat := ((49847269749125033036682717600638151506675601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082P06AtanArgument : Rat := ((2328876850265791639267 : Rat) / 338995787550000000000)
theorem q11EdgeS002G035082P06U_exact : q11EdgeS002G035082X - pinnedEdge 6 = q11EdgeS002G035082P06U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (32 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (6986630550797374917801 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 6) = N3.frac (6986630550797374917801) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P06U = N3.frac (6986630550797374917801) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6986630550797374917801 : Int) * 5039444834987502245000 = (6986630550797374917801 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 6) = q11EdgeS002G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P06LogArgument_exact : q11EdgeS002G035082P06U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P06LogArgument := by
  have hBridge1 : q11EdgeS002G035082P06U = N3.frac (6986630550797374917801) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6986630550797374917801 : Int) * (6986630550797374917801 : Int) * (25396004244882213731232465343880040025000000 : Int) = (48813006453335230421660217600638151506675601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082P06U * q11EdgeS002G035082P06U) = N3.frac (48813006453335230421660217600638151506675601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06U ^ 2) = (q11EdgeS002G035082P06U * q11EdgeS002G035082P06U) := pow_two q11EdgeS002G035082P06U
  have hBridge8 : (q11EdgeS002G035082P06U ^ 2) = N3.frac (48813006453335230421660217600638151506675601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48813006453335230421660217600638151506675601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P06U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P06LogArgument = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 = (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P06U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P06AtanArgument_exact : q11EdgeS002G035082P06U / q11EdgeS002G035082Y = q11EdgeS002G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P06U = N3.frac (6986630550797374917801) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6986630550797374917801 : Int) * 1007888966997500449 * (338995787550000000000 : Int) = (2328876850265791639267 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P06U / q11EdgeS002G035082Y) = N3.frac (2328876850265791639267) (338995787550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P06AtanArgument = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hInt10 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2328876850265791639267 : Int) * 338995787550000000000 = (2328876850265791639267 : Int) * 338995787550000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P06U / q11EdgeS002G035082Y) = q11EdgeS002G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P06LogK : Int := 1
def q11EdgeS002G035082P06LogDown : Rat := ((539530275841 : Rat) / 549755813888)
def q11EdgeS002G035082P06LogUp : Rat := ((1079060551683 : Rat) / 1099511627776)
def q11EdgeS002G035082P06LogY : Rat := ((-10225538047 : Rat) / 1089286089729)
theorem q11EdgeS002G035082P06LogK_exact : logRed q11EdgeS002G035082P06LogArgument = q11EdgeS002G035082P06LogK := by
  have hBridge1 : q11EdgeS002G035082P06LogArgument = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3711617686395530951009816169686650237315599 : Int) * 49847269749125033036682717600638151506675601 + (7285162115873614105879020236194643965188910 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P06LogArgument.num = (49847269749125033036682717600638151506675601 : Int) ∧ q11EdgeS002G035082P06LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (-3711617686395530951009816169686650237315599) (7285162115873614105879020236194643965188910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49847269749125033036682717600638151506675601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49847269749125033036682717600638151506675601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49847269749125033036682717600638151506675601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50792008489764427462464930687760080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49847269749125033036682717600638151506675601 : Int) * 1 * (50792008489764427462464930687760080050000000 : Int) = (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P06LogArgument / pow2z (1 : Int)) = N3.frac (49847269749125033036682717600638151506675601) (50792008489764427462464930687760080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50792008489764427462464930687760080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50792008489764427462464930687760080049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49847269749125033036682717600638151506675601 : Int) * 3 ≤ (4 : Int) * 50792008489764427462464930687760080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53626224711682610739811569949125865679973197 rfl
  have hBridge42 : (q11EdgeS002G035082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50792008489764427462464930687760080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50792008489764427462464930687760080049999999 rfl
  have hInt45 : (2 : Int) * 50792008489764427462464930687760080050000000 ≤ (49847269749125033036682717600638151506675601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47957792267846244185118291426394294420026803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49847269749125033036682717600638151506675601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G035082P06LogDown_exact : rdn (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK) = q11EdgeS002G035082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogArgument = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50792008489764427462464930687760080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49847269749125033036682717600638151506675601 : Int) * 1 * (50792008489764427462464930687760080050000000 : Int) = (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK) = N3.frac (49847269749125033036682717600638151506675601) (50792008489764427462464930687760080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50792008489764427462464930687760080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079060551682 : Int) * 50792008489764427462464930687760080050000000 ≤ (49847269749125033036682717600638151506675601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47797478046511692812695395863114841793093376 rfl
  have hInt18 : (49847269749125033036682717600638151506675601 : Int) * 1099511627776 < ((1079060551682 : Int)+1) * 50792008489764427462464930687760080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2994530443252734649769534824645238256906623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK)) = N3.frac (1079060551682) 1099511627776 := root129_rdn_cert (1079060551682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P06LogDown = N3.frac (539530275841) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079060551682 : Int) * 549755813888 = (539530275841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK)) = q11EdgeS002G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P06LogUp_exact : rup (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK) = q11EdgeS002G035082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogArgument = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50792008489764427462464930687760080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49847269749125033036682717600638151506675601 : Int) * 1 * (50792008489764427462464930687760080050000000 : Int) = (49847269749125033036682717600638151506675601 : Int) * 25396004244882213731232465343880040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK) = N3.frac (49847269749125033036682717600638151506675601) (50792008489764427462464930687760080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50792008489764427462464930687760080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079060551683 : Int)-1) * 50792008489764427462464930687760080050000000 < (49847269749125033036682717600638151506675601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47797478046511692812695395863114841793093375 rfl
  have hInt18 : (49847269749125033036682717600638151506675601 : Int) * 1099511627776 ≤ (1079060551683 : Int) * 50792008489764427462464930687760080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994530443252734649769534824645238256906624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK)) = N3.frac (1079060551683) 1099511627776 := root129_rup_cert (1079060551683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P06LogUp = N3.frac (1079060551683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079060551683 : Int) * 1099511627776 = (1079060551683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P06LogArgument / pow2z q11EdgeS002G035082P06LogK)) = q11EdgeS002G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P06LogY_exact : logCoordinate q11EdgeS002G035082P06LogDown = q11EdgeS002G035082P06LogY := by
  have hBridge1 : q11EdgeS002G035082P06LogDown = N3.frac (539530275841) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((539530275841 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10225538047 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P06LogDown - (1 : Rat)) = N3.frac (-10225538047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((539530275841 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1089286089729 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P06LogDown + (1 : Rat)) = N3.frac (1089286089729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10225538047 : Int) * 549755813888 * (1089286089729 : Int) = (-10225538047 : Int) * 549755813888 * (1089286089729 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P06LogDown - (1 : Rat)) / (q11EdgeS002G035082P06LogDown + (1 : Rat))) = N3.frac (-10225538047) (1089286089729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P06LogDown = ((q11EdgeS002G035082P06LogDown - (1 : Rat)) / (q11EdgeS002G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P06LogDown = N3.frac (-10225538047) (1089286089729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt23 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10225538047 : Int) * 1089286089729 = (-10225538047 : Int) * 1089286089729 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P06LogDown = q11EdgeS002G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P06LogH0 : Rat := ((11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332 : Rat) / 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585)
def q11EdgeS002G035082P06LogH1 : Rat := ((3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683 : Rat) / 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185)
def q11EdgeS002G035082P06LogH2 : Rat := ((1588125393764586787846444724892025338079728651446328073453980600498382432 : Rat) / 7940127144241091864208985886188464759698080653520033056763712619782068785)
def q11EdgeS002G035082P06LogH3 : Rat := ((191207650349869034050200074763857923823366833415 : Rat) / 1338361814547483499951517810728761458097122626877)
def q11EdgeS002G035082P06LogH4 : Rat := ((161147248058064212757972 : Rat) / 1450220670894227270247539)
def q11EdgeS002G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P06LogP1 : Rat := ((104561628350644574209 : Rat) / 1186544185277095039293441)
def q11EdgeS002G035082P06LogP2 : Rat := ((10933134123338319180271321926210907975681 : Rat) / 1407887103614885240208739515182203611764505620481)
def q11EdgeS002G035082P06LogP3 : Rat := ((1143186306912251607720648320936683999205179312531946371811329 : Rat) / 1670520256320853093508903524107183494897518267363955006747690187538565121)
def q11EdgeS002G035082P06LogP4 : Rat := ((119533421758904757077694016167288591390718595899944509115545542337417857287413761 : Rat) / 1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361)
def q11EdgeS002G035082P06LogP5 : Rat := ((12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049 : Rat) / 2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201)
def q11EdgeS002G035082P06LogP6 : Rat := ((1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241 : Rat) / 2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641)
theorem q11EdgeS002G035082P06LogH6_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 6 0 = q11EdgeS002G035082P06LogH6 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P06LogH5_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 5 1 = q11EdgeS002G035082P06LogH5 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1186544185277095039293441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH6)) = q11EdgeS002G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 5 0 q11EdgeS002G035082P06LogH6 q11EdgeS002G035082P06LogH5 q11EdgeS002G035082P06LogH6_exact hBridge32
theorem q11EdgeS002G035082P06LogH4_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 4 2 = q11EdgeS002G035082P06LogH4 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH4 = N3.frac (161147248058064212757972) (1450220670894227270247539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13051986038048045432227851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (1 : Int) * (13051986038048045432227851 : Int) = (104561628350644574209 : Int) * 1186544185277095039293441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH5) = N3.frac (104561628350644574209) (13051986038048045432227851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13051986038048045432227851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1450220670894227270247539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13051986038048045432227851 + (104561628350644574209 : Int) * 9) * (1450220670894227270247539 : Int) = (161147248058064212757972 : Int) * 9 * 13051986038048045432227851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH5)) = N3.frac (161147248058064212757972) (1450220670894227270247539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1450220670894227270247539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1450220670894227270247539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161147248058064212757972 : Int) * 1450220670894227270247539 = (161147248058064212757972 : Int) * 1450220670894227270247539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH5)) = q11EdgeS002G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 4 1 q11EdgeS002G035082P06LogH5 q11EdgeS002G035082P06LogH4 q11EdgeS002G035082P06LogH5_exact hBridge32
theorem q11EdgeS002G035082P06LogH3_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 3 3 = q11EdgeS002G035082P06LogH3 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH3 = N3.frac (191207650349869034050200074763857923823366833415) (1338361814547483499951517810728761458097122626877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH4 = N3.frac (161147248058064212757972) (1450220670894227270247539) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1450220670894227270247539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191194544935354785707359687246965922585303232411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (161147248058064212757972 : Int) * (191194544935354785707359687246965922585303232411 : Int) = (1872202073464048977198216698857319723371572 : Int) * 1186544185277095039293441 * 1450220670894227270247539 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH4) = N3.frac (1872202073464048977198216698857319723371572) (191194544935354785707359687246965922585303232411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191194544935354785707359687246965922585303232411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1338361814547483499951517810728761458097122626877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191194544935354785707359687246965922585303232411 + (1872202073464048977198216698857319723371572 : Int) * 7) * (1338361814547483499951517810728761458097122626877 : Int) = (191207650349869034050200074763857923823366833415 : Int) * 7 * 191194544935354785707359687246965922585303232411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH4)) = N3.frac (191207650349869034050200074763857923823366833415) (1338361814547483499951517810728761458097122626877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1338361814547483499951517810728761458097122626877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1338361814547483499951517810728761458097122626877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191207650349869034050200074763857923823366833415 : Int) * 1338361814547483499951517810728761458097122626877 = (191207650349869034050200074763857923823366833415 : Int) * 1338361814547483499951517810728761458097122626877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH4)) = q11EdgeS002G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 3 2 q11EdgeS002G035082P06LogH4 q11EdgeS002G035082P06LogH3 q11EdgeS002G035082P06LogH4_exact hBridge32
theorem q11EdgeS002G035082P06LogH2_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 2 4 = q11EdgeS002G035082P06LogH2 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH2 = N3.frac (1588125393764586787846444724892025338079728651446328073453980600498382432) (7940127144241091864208985886188464759698080653520033056763712619782068785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH3 = N3.frac (191207650349869034050200074763857923823366833415) (1338361814547483499951517810728761458097122626877) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1338361814547483499951517810728761458097122626877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1588025428848218372841797177237692951939616130704006611352742523956413757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (191207650349869034050200074763857923823366833415 : Int) * (1588025428848218372841797177237692951939616130704006611352742523956413757 : Int) = (19992983273683000929509530866477228022504148464292420247615308393735 : Int) * 1186544185277095039293441 * 1338361814547483499951517810728761458097122626877 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH3) = N3.frac (19992983273683000929509530866477228022504148464292420247615308393735) (1588025428848218372841797177237692951939616130704006611352742523956413757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1588025428848218372841797177237692951939616130704006611352742523956413757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7940127144241091864208985886188464759698080653520033056763712619782068785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1588025428848218372841797177237692951939616130704006611352742523956413757 + (19992983273683000929509530866477228022504148464292420247615308393735 : Int) * 5) * (7940127144241091864208985886188464759698080653520033056763712619782068785 : Int) = (1588125393764586787846444724892025338079728651446328073453980600498382432 : Int) * 5 * 1588025428848218372841797177237692951939616130704006611352742523956413757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH3)) = N3.frac (1588125393764586787846444724892025338079728651446328073453980600498382432) (7940127144241091864208985886188464759698080653520033056763712619782068785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7940127144241091864208985886188464759698080653520033056763712619782068785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7940127144241091864208985886188464759698080653520033056763712619782068785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1588125393764586787846444724892025338079728651446328073453980600498382432 : Int) * 7940127144241091864208985886188464759698080653520033056763712619782068785 = (1588125393764586787846444724892025338079728651446328073453980600498382432 : Int) * 7940127144241091864208985886188464759698080653520033056763712619782068785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH3)) = q11EdgeS002G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 2 3 q11EdgeS002G035082P06LogH3 q11EdgeS002G035082P06LogH2 q11EdgeS002G035082P06LogH3_exact hBridge32
theorem q11EdgeS002G035082P06LogH1_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 1 5 = q11EdgeS002G035082P06LogH1 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH1 = N3.frac (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683) (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH2 = N3.frac (1588125393764586787846444724892025338079728651446328073453980600498382432) (7940127144241091864208985886188464759698080653520033056763712619782068785) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7940127144241091864208985886188464759698080653520033056763712619782068785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (1588125393764586787846444724892025338079728651446328073453980600498382432 : Int) * (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) = (166056977197033795771598872253965920201085189764078344663107274001322782074420737061885896288 : Int) * 1186544185277095039293441 * 7940127144241091864208985886188464759698080653520033056763712619782068785 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH2) = N3.frac (166056977197033795771598872253965920201085189764078344663107274001322782074420737061885896288) (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 + (166056977197033795771598872253965920201085189764078344663107274001322782074420737061885896288 : Int) * 3) * (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) = (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683 : Int) * 3 * 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH2)) = N3.frac (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683) (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683 : Int) * 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 = (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683 : Int) * 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH2)) = q11EdgeS002G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 1 4 q11EdgeS002G035082P06LogH2 q11EdgeS002G035082P06LogH1 q11EdgeS002G035082P06LogH2_exact hBridge32
theorem q11EdgeS002G035082P06LogH0_exact : hsum (q11EdgeS002G035082P06LogY ^ 2) 0 6 = q11EdgeS002G035082P06LogH0 := by
  have hBridge1 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt2 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge6 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge8 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P06LogH0 = N3.frac (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332) (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P06LogH1 = N3.frac (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683) (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185) := rfl
  have hInt19 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104561628350644574209 : Int) * (3140603288097228244647899816489859486155658147344060604669196994010111944943697867850971106342683 : Int) * (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) = (328386593806834710262204647230732267642855093787049134326495554095725210688177843777834189610696973818615739777662747 : Int) * 1186544185277095039293441 * 9421311693360093632556384652852816560706371186462889578973601660208331866484870341341727661339185 := rfl
  have hBridge23 : ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH1) = N3.frac (328386593806834710262204647230732267642855093787049134326495554095725210688177843777834189610696973818615739777662747) (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 + (328386593806834710262204647230732267642855093787049134326495554095725210688177843777834189610696973818615739777662747 : Int) * 1) * (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) = (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332 : Int) * 1 * 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH1)) = N3.frac (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332) (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332 : Int) * 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 = (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332 : Int) * 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P06LogY ^ 2) * q11EdgeS002G035082P06LogH1)) = q11EdgeS002G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 0 5 q11EdgeS002G035082P06LogH1 q11EdgeS002G035082P06LogH0 q11EdgeS002G035082P06LogH1_exact hBridge32
theorem q11EdgeS002G035082P06LogP0_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P06LogP0 := by
  have hBridge1 : q11EdgeS002G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P06LogP1_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P06LogP1 := by
  have hBridge1 : q11EdgeS002G035082P06LogP1 = N3.frac (104561628350644574209) (1186544185277095039293441) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104561628350644574209 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP0 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104561628350644574209 : Int) * 1186544185277095039293441 = (104561628350644574209 : Int) * 1186544185277095039293441 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP0 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 0 q11EdgeS002G035082P06LogP0 q11EdgeS002G035082P06LogP1 q11EdgeS002G035082P06LogP0_exact hBridge19
theorem q11EdgeS002G035082P06LogP2_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P06LogP2 := by
  have hBridge1 : q11EdgeS002G035082P06LogP2 = N3.frac (10933134123338319180271321926210907975681) (1407887103614885240208739515182203611764505620481) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP1 = N3.frac (104561628350644574209) (1186544185277095039293441) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1407887103614885240208739515182203611764505620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104561628350644574209 : Int) * (104561628350644574209 : Int) * (1407887103614885240208739515182203611764505620481 : Int) = (10933134123338319180271321926210907975681 : Int) * 1186544185277095039293441 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP1 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (10933134123338319180271321926210907975681) (1407887103614885240208739515182203611764505620481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1407887103614885240208739515182203611764505620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1407887103614885240208739515182203611764505620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10933134123338319180271321926210907975681 : Int) * 1407887103614885240208739515182203611764505620481 = (10933134123338319180271321926210907975681 : Int) * 1407887103614885240208739515182203611764505620481 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP1 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 1 q11EdgeS002G035082P06LogP1 q11EdgeS002G035082P06LogP2 q11EdgeS002G035082P06LogP1_exact hBridge19
theorem q11EdgeS002G035082P06LogP3_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P06LogP3 := by
  have hBridge1 : q11EdgeS002G035082P06LogP3 = N3.frac (1143186306912251607720648320936683999205179312531946371811329) (1670520256320853093508903524107183494897518267363955006747690187538565121) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP2 = N3.frac (10933134123338319180271321926210907975681) (1407887103614885240208739515182203611764505620481) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (1407887103614885240208739515182203611764505620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1670520256320853093508903524107183494897518267363955006747690187538565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10933134123338319180271321926210907975681 : Int) * (104561628350644574209 : Int) * (1670520256320853093508903524107183494897518267363955006747690187538565121 : Int) = (1143186306912251607720648320936683999205179312531946371811329 : Int) * 1407887103614885240208739515182203611764505620481 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP2 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (1143186306912251607720648320936683999205179312531946371811329) (1670520256320853093508903524107183494897518267363955006747690187538565121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1670520256320853093508903524107183494897518267363955006747690187538565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1670520256320853093508903524107183494897518267363955006747690187538565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143186306912251607720648320936683999205179312531946371811329 : Int) * 1670520256320853093508903524107183494897518267363955006747690187538565121 = (1143186306912251607720648320936683999205179312531946371811329 : Int) * 1670520256320853093508903524107183494897518267363955006747690187538565121 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP2 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 2 q11EdgeS002G035082P06LogP2 q11EdgeS002G035082P06LogP3 q11EdgeS002G035082P06LogP2_exact hBridge19
theorem q11EdgeS002G035082P06LogP4_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P06LogP4 := by
  have hBridge1 : q11EdgeS002G035082P06LogP4 = N3.frac (119533421758904757077694016167288591390718595899944509115545542337417857287413761) (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP3 = N3.frac (1143186306912251607720648320936683999205179312531946371811329) (1670520256320853093508903524107183494897518267363955006747690187538565121) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (1670520256320853093508903524107183494897518267363955006747690187538565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1143186306912251607720648320936683999205179312531946371811329 : Int) * (104561628350644574209 : Int) * (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 : Int) = (119533421758904757077694016167288591390718595899944509115545542337417857287413761 : Int) * 1670520256320853093508903524107183494897518267363955006747690187538565121 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP3 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (119533421758904757077694016167288591390718595899944509115545542337417857287413761) (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119533421758904757077694016167288591390718595899944509115545542337417857287413761 : Int) * 1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 = (119533421758904757077694016167288591390718595899944509115545542337417857287413761 : Int) * 1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP3 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 3 q11EdgeS002G035082P06LogP3 q11EdgeS002G035082P06LogP4 q11EdgeS002G035082P06LogP3_exact hBridge19
theorem q11EdgeS002G035082P06LogP5_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P06LogP5 := by
  have hBridge1 : q11EdgeS002G035082P06LogP5 = N3.frac (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049) (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP4 = N3.frac (119533421758904757077694016167288591390718595899944509115545542337417857287413761) (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119533421758904757077694016167288591390718595899944509115545542337417857287413761 : Int) * (104561628350644574209 : Int) * (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 : Int) = (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049 : Int) * 1982146096525110608407966641249553614070691080788296249082757751887986704377336357529038806671361 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP4 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049) (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049 : Int) * 2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 = (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049 : Int) * 2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP4 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 4 q11EdgeS002G035082P06LogP4 q11EdgeS002G035082P06LogP5 q11EdgeS002G035082P06LogP4_exact hBridge19
theorem q11EdgeS002G035082P06LogP6_exact : (q11EdgeS002G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P06LogP6 := by
  have hBridge1 : q11EdgeS002G035082P06LogP6 = N3.frac (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241) (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641) := rfl
  have hBridge2 : q11EdgeS002G035082P06LogP5 = N3.frac (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049) (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201) := rfl
  have hBridge3 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hInt4 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge8 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge10 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge9.trans hBridge8
  have hInt11 : (2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12498609221435450673384183216002612892206390719394228196656657580491322349895513936821233960652290049 : Int) * (104561628350644574209 : Int) * (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 : Int) = (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241 : Int) * 2351903925201561549390251147075183201030898887439137486260960555587102308550290017767844159920059510442577912946529843201 * 1186544185277095039293441 := rfl
  have hBridge15 : (q11EdgeS002G035082P06LogP5 * (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241) (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241 : Int) * 2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 = (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241 : Int) * 2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 := rfl
  have hBridge19 : (q11EdgeS002G035082P06LogP5 * (q11EdgeS002G035082P06LogY ^ 2)) = q11EdgeS002G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06LogY ^ 2) 5 q11EdgeS002G035082P06LogP5 q11EdgeS002G035082P06LogP6 q11EdgeS002G035082P06LogP5_exact hBridge19
def q11EdgeS002G035082P06LogPositive : QI := ⟨((92684965043 : Rat) / 137438953472), ((370739860173 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082P06LogPositive_exact : logPos q11EdgeS002G035082P06LogArgument q11EdgeS002G035082P06LogK = q11EdgeS002G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P06LogArgument q11EdgeS002G035082P06LogK q11EdgeS002G035082P06LogDown q11EdgeS002G035082P06LogUp q11EdgeS002G035082P06LogY q11EdgeS002G035082P06LogH0 q11EdgeS002G035082P06LogP6 q11EdgeS002G035082P06LogPositive
    q11EdgeS002G035082P06LogDown_exact q11EdgeS002G035082P06LogUp_exact q11EdgeS002G035082P06LogY_exact q11EdgeS002G035082P06LogH0_exact q11EdgeS002G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06LogDown = N3.frac (539530275841) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082P06LogUp = N3.frac (1079060551683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P06LogY = N3.frac (-10225538047) (1089286089729) := rfl
  have hBridge7 : q11EdgeS002G035082P06LogH0 = N3.frac (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332) (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585) := rfl
  have hBridge8 : q11EdgeS002G035082P06LogP6 = N3.frac (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241) (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (539530275841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539530275840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1089286089729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089286089728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10225538047 : Int) * 1 < (0 : Int) * 1089286089729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10225538046 rfl
  have hBridge16 : q11EdgeS002G035082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082P06LogY) = N3.frac (10225538047) (1089286089729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10225538047) (1089286089729))
  have hInt18 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10225538047 : Int) * (11179130994033327779342937409881126193957717813909440533214200741245878302887992583283530939982486147842861782214024448332 : Int) * (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) = (-114312629311884723193693227145479089643522945015420649984865776880305330768112958139819561815292585618417650131391734893407051687604 : Int) * 1089286089729 * 11178802607439520944632675205233895461690074958815653484079874245691782577677304405439753105792875450869043166474246785585 := rfl
  have hBridge22 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0) = N3.frac (-114312629311884723193693227145479089643522945015420649984865776880305330768112958139819561815292585618417650131391734893407051687604) (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-114312629311884723193693227145479089643522945015420649984865776880305330768112958139819561815292585618417650131391734893407051687604 : Int) * (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) = (-228625258623769446387386454290958179287045890030841299969731553760610661536225916279639123630585171236835300262783469786814103375208 : Int) * 1 * 12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) = N3.frac (-228625258623769446387386454290958179287045890030841299969731553760610661536225916279639123630585171236835300262783469786814103375208) (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3039803075109765538452270212678437748816132000378229275554162922258678885142920754657430587200811978357079557720717510897586481697524698456290297809194892289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10225538047 : Int) * (1306874932311672727977661063662328109113369198243115562396602618083569319454352437529195167910598298534532676132372746241 : Int) * (3039803075109765538452270212678437748816132000378229275554162922258678885142920754657430587200811978357079557720717510897586481697524698456290297809194892289 : Int) = (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 1089286089729 * 2790637926778288719916717614355901875426116392084568726852172552057116277644194709122749702397353800512372684075650418231346133354387643557744641 := rfl
  have hBridge32 : ((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) = N3.frac (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327) (3039803075109765538452270212678437748816132000378229275554162922258678885142920754657430587200811978357079557720717510897586481697524698456290297809194892289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1089286089729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10225538047 : Int) * (-10225538047 : Int) * (1186544185277095039293441 : Int) = (104561628350644574209 : Int) * 1089286089729 * 1089286089729 := rfl
  have hBridge37 : (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) = N3.frac (104561628350644574209) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082P06LogY ^ 2) = (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogY) := pow_two q11EdgeS002G035082P06LogY
  have hBridge39 : (q11EdgeS002G035082P06LogY ^ 2) = N3.frac (104561628350644574209) (1186544185277095039293441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1186544185277095039293441 - (104561628350644574209 : Int) * 1) * (1186544185277095039293441 : Int) = (1186439623648744394719232 : Int) * 1 * 1186544185277095039293441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2)) = N3.frac (1186439623648744394719232) (1186544185277095039293441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3039803075109765538452270212678437748816132000378229275554162922258678885142920754657430587200811978357079557720717510897586481697524698456290297809194892289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1186544185277095039293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3039535199068280790291704282439644778025471836447523313461394588915078855849887140902048911329224694841152060340561834514391899962044871793805823867751497728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1186439623648744394719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 1186544185277095039293441 * (3039535199068280790291704282439644778025471836447523313461394588915078855849887140902048911329224694841152060340561834514391899962044871793805823867751497728 : Int) = (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 3039803075109765538452270212678437748816132000378229275554162922258678885142920754657430587200811978357079557720717510897586481697524698456290297809194892289 * (1186439623648744394719232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))) = N3.frac (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327) (3039535199068280790291704282439644778025471836447523313461394588915078855849887140902048911329224694841152060340561834514391899962044871793805823867751497728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3039535199068280790291704282439644778025471836447523313461394588915078855849887140902048911329224694841152060340561834514391899962044871793805823867751497728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * (1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 : Int) = (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 1 * 3039535199068280790291704282439644778025471836447523313461394588915078855849887140902048911329224694841152060340561834514391899962044871793805823867751497728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2)))) = N3.frac (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327) (1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G035082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G035082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1079060551683 : Int) * 549755813888 - (539530275841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079060551682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (539530275841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1079060551682 : Int) = (1 : Int) * 1099511627776 * (539530275841 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) / q11EdgeS002G035082P06LogDown) = N3.frac (1) (1079060551682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-228625258623769446387386454290958179287045890030841299969731553760610661536225916279639123630585171236835300262783469786814103375208 : Int) * 1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 - (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465) * (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) = (-10985627664826365971284079777573282993398888145012839282037694766236763480327666729049383254989189805146368037547135545012007647444725963048345419390105371263 : Int) * 12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 * 1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) = N3.frac (-10985627664826365971284079777573282993398888145012839282037694766236763480327666729049383254989189805146368037547135545012007647444725963048345419390105371263) (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10985627664826365971284079777573282993398888145012839282037694766236763480327666729049383254989189805146368037547135545012007647444725963048345419390105371263 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) * (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Int) = (37630279886598600289438416050612100446876148457425528513888769784098219514433046770876935794823581720777909922703142551947728419217688727481797331440905843725155086636424113 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogK : Rat) * L2.lo)) = N3.frac (37630279886598600289438416050612100446876148457425528513888769784098219514433046770876935794823581720777909922703142551947728419217688727481797331440905843725155086636424113) (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-228625258623769446387386454290958179287045890030841299969731553760610661536225916279639123630585171236835300262783469786814103375208 : Int) * 1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 + (13363499343023559142147854572549625240336324172992863739104262574753348301642378129701975862758376396198328223156306325073221731327 : Int) * 12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465) * (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) = (-10985627664826365971284069487678788865258348691164818418826259707267150275822587618767200694910997540515208167025721221062182574731994132692475113009372249473 : Int) * 12176914180110145174635923084553722542314740873577203900629201370595655268585759118990693897300304558064257885664440668650432133756465 * 1519767599534140395145852141219822389012735918223761656730697294457539427924943570451024455664612347420576030170280917257195949981022435896902911933875748864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) = N3.frac (-10985627664826365971284069487678788865258348691164818418826259707267150275822587618767200694910997540515208167025721221062182574731994132692475113009372249473) (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079060551682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10985627664826365971284069487678788865258348691164818418826259707267150275822587618767200694910997540515208167025721221062182574731994132692475113009372249473 : Int) * 1079060551682 + (1 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) * (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) = (-10985627664284125292659876220039396434314437757786478214864785983871257750964495593310619516212846752905943673945940948995552267908203507907723407525972589953 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 * 1079060551682 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) / q11EdgeS002G035082P06LogDown)) = N3.frac (-10985627664284125292659876220039396434314437757786478214864785983871257750964495593310619516212846752905943673945940948995552267908203507907723407525972589953) (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10985627664284125292659876220039396434314437757786478214864785983871257750964495593310619516212846752905943673945940948995552267908203507907723407525972589953 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640) * (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Int) = (37630279886650312390345676381132208728127636519482641463922225834101429006849856767873330564351727160580467751514031829384306898140731082855622638581907203581789953455285327 : Int) * 585110525820644052131153074369631619769903328516148237841318458366152679751103274623644415430875753756921771615558153144020440742693637820307621094542163312640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) / q11EdgeS002G035082P06LogDown)) + ((q11EdgeS002G035082P06LogK : Rat) * L2.hi)) = N3.frac (37630279886650312390345676381132208728127636519482641463922225834101429006849856767873330564351727160580467751514031829384306898140731082855622638581907203581789953455285327) (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741479720344 : Int) * 55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 ≤ (37630279886598600289438416050612100446876148457425528513888769784098219514433046770876935794823581720777909922703142551947728419217688727481797331440905843725155086636424113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49433667748187618773309454943247910357021381264067837037505012929010992392934515451775924255148622153732503357914835017387265335753384252880682299108328865660981176526962688 rfl
  have hInt115 : (37630279886598600289438416050612100446876148457425528513888769784098219514433046770876935794823581720777909922703142551947728419217688727481797331440905843725155086636424113 : Int) * 1099511627776 < ((741479720344 : Int)+1) * 55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6366820325222801847718784723655739904848366709960582251255978965344083419510483730319070807762960197658504219557675620279478967253134856874606883034135134339018823473037311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogK : Rat) * L2.lo))) = N3.frac (741479720344) 1099511627776 := root129_rdn_cert (741479720344 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741479720346 : Int)-1) * 55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 < (37630279886650312390345676381132208728127636519482641463922225834101429006849856767873330564351727160580467751514031829384306898140731082855622638581907203581789953455285327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50491235919035770579037244294945521629799596060414032946728140066197404643305200117064485156018818206574715688839196344364928624014589581590955043564009275344045520298442751 rfl
  have hInt119 : (37630279886650312390345676381132208728127636519482641463922225834101429006849856767873330564351727160580467751514031829384306898140731082855622638581907203581789953455285327 : Int) * 1099511627776 ≤ (741479720346 : Int) * 55800488073410420621028239666903650261869747974028419288760991894355075812444999182094995062911582351391007577472510637666744303006519109755289182142464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309252154374650041990995371958128632070151913614386342032851828157671169139799065030509906892764144816291888633314293301815678991929528164334138578454724655954479701557248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) / q11EdgeS002G035082P06LogDown)) + ((q11EdgeS002G035082P06LogK : Rat) * L2.hi))) = N3.frac (741479720346) 1099511627776 := root129_rup_cert (741479720346 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082P06LogPositive.lo = N3.frac (92684965043) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G035082P06LogPositive.hi = N3.frac (370739860173) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741479720344 : Int) * 137438953472 = (92684965043 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogK : Rat) * L2.lo))) = q11EdgeS002G035082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741479720346 : Int) * 549755813888 = (370739860173 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082P06LogY * q11EdgeS002G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P06LogY) * q11EdgeS002G035082P06LogP6) / ((1 : Rat) - (q11EdgeS002G035082P06LogY ^ 2))))) + ((q11EdgeS002G035082P06LogUp - q11EdgeS002G035082P06LogDown) / q11EdgeS002G035082P06LogDown)) + ((q11EdgeS002G035082P06LogK : Rat) * L2.hi))) = q11EdgeS002G035082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082P06LogValue : QI := ⟨((92684965043 : Rat) / 137438953472), ((370739860173 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082P06LogValue_exact : logI q11EdgeS002G035082P06LogArgument = q11EdgeS002G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P06LogArgument q11EdgeS002G035082P06LogK q11EdgeS002G035082P06LogPositive q11EdgeS002G035082P06LogValue q11EdgeS002G035082P06LogK_exact q11EdgeS002G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06LogArgument = N3.frac (49847269749125033036682717600638151506675601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (49847269749125033036682717600638151506675601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49847269749125033036682717600638151506675600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P06LogPositive.lo = N3.frac (92684965043) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G035082P06LogPositive.hi = N3.frac (370739860173) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G035082P06LogValue.lo = N3.frac (92684965043) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G035082P06LogValue.hi = N3.frac (370739860173) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (92684965043 : Int) * 137438953472 = (92684965043 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G035082P06LogPositive.lo = q11EdgeS002G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370739860173 : Int) * 549755813888 = (370739860173 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G035082P06LogPositive.hi = q11EdgeS002G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P06AtanMagnitude : Rat := ((2328876850265791639267 : Rat) / 338995787550000000000)
def q11EdgeS002G035082P06AtanReduced : Rat := ((338995787550000000000 : Rat) / 2328876850265791639267)
def q11EdgeS002G035082P06AtanRatio : Rat := ((-972893700065791639267 : Rat) / 9654503188613166557068)
def q11EdgeS002G035082P06AtanDown : Rat := ((-110798858825 : Rat) / 1099511627776)
def q11EdgeS002G035082P06AtanUp : Rat := ((-13849857353 : Rat) / 137438953472)
def q11EdgeS002G035082P06AtanIndex : Nat := 1
theorem q11EdgeS002G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P06AtanArgument = q11EdgeS002G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P06AtanArgument = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt5 : (0 : Int) * 338995787550000000000 ≤ (2328876850265791639267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328876850265791639267 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P06AtanMagnitude = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hInt8 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2328876850265791639267 : Int) * 338995787550000000000 = (2328876850265791639267 : Int) * 338995787550000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P06AtanArgument = q11EdgeS002G035082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P06AtanMagnitude = q11EdgeS002G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P06AtanMagnitude = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt5 : (1 : Int) * 338995787550000000000 < (2328876850265791639267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989881062715791639266 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 338995787550000000000 * (2328876850265791639267 : Int) = (338995787550000000000 : Int) * 1 * (2328876850265791639267 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P06AtanMagnitude) = N3.frac (338995787550000000000) (2328876850265791639267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P06AtanReduced = N3.frac (338995787550000000000) (2328876850265791639267) := rfl
  have hInt14 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (338995787550000000000 : Int) * 2328876850265791639267 = (338995787550000000000 : Int) * 2328876850265791639267 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P06AtanMagnitude) = q11EdgeS002G035082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P06AtanIndex_exact : atIdx q11EdgeS002G035082P06AtanReduced = q11EdgeS002G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P06AtanReduced = N3.frac (338995787550000000000) (2328876850265791639267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2328876850265791639267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328876850265791639266 rfl
  have hInt12 : (1 : Int) * 2328876850265791639267 ≤ (338995787550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383089450134208360733 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2328876850265791639267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328876850265791639266 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (338995787550000000000 : Int) * 8 < (3 : Int) * 2328876850265791639267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4274664250397374917800 rfl
  have hBridge25 : q11EdgeS002G035082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G035082P06AtanIndex]
theorem q11EdgeS002G035082P06AtanRatio_exact : (q11EdgeS002G035082P06AtanReduced - (q11EdgeS002G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P06AtanReduced * ((q11EdgeS002G035082P06AtanIndex : Rat) / 4)) = q11EdgeS002G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P06AtanReduced = N3.frac (338995787550000000000) (2328876850265791639267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G035082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G035082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9315507401063166557068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((338995787550000000000 : Int) * 4 - (1 : Int) * 2328876850265791639267) * (9315507401063166557068 : Int) = (-972893700065791639267 : Int) * 2328876850265791639267 * 4 := rfl
  have hBridge16 : (q11EdgeS002G035082P06AtanReduced - ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-972893700065791639267) (9315507401063166557068) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338995787550000000000 : Int) * (1 : Int) * (2328876850265791639267 : Int) = (84748946887500000000 : Int) * 2328876850265791639267 * 4 := rfl
  have hBridge22 : (q11EdgeS002G035082P06AtanReduced * ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (84748946887500000000) (2328876850265791639267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2328876850265791639267 + (84748946887500000000 : Int) * 1) * (2328876850265791639267 : Int) = (2413625797153291639267 : Int) * 1 * 2328876850265791639267 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P06AtanReduced * ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2413625797153291639267) (2328876850265791639267) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9315507401063166557068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2328876850265791639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9654503188613166557068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2413625797153291639267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-972893700065791639267 : Int) * 2328876850265791639267 * (9654503188613166557068 : Int) = (-972893700065791639267 : Int) * 9315507401063166557068 * (2413625797153291639267 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P06AtanReduced - ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P06AtanReduced * ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-972893700065791639267) (9654503188613166557068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P06AtanRatio = N3.frac (-972893700065791639267) (9654503188613166557068) := rfl
  have hInt35 : (9654503188613166557068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9654503188613166557068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-972893700065791639267 : Int) * 9654503188613166557068 = (-972893700065791639267 : Int) * 9654503188613166557068 := rfl
  have hBridge38 : ((q11EdgeS002G035082P06AtanReduced - ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P06AtanReduced * ((q11EdgeS002G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P06AtanDown_exact : rdn q11EdgeS002G035082P06AtanRatio = q11EdgeS002G035082P06AtanDown := by
  have hBridge1 : q11EdgeS002G035082P06AtanRatio = N3.frac (-972893700065791639267) (9654503188613166557068) := rfl
  have hInt2 : 0 < (9654503188613166557068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110798858825 : Int) * 9654503188613166557068 ≤ (-972893700065791639267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8308505308278068444908 rfl
  have hInt4 : (-972893700065791639267 : Int) * 1099511627776 < ((-110798858825 : Int)+1) * 9654503188613166557068 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345997880335098112159 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P06AtanRatio) = N3.frac (-110798858825) 1099511627776 := root129_rdn_cert (-110798858825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110798858825 : Int) * 1099511627776 = (-110798858825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P06AtanRatio) = q11EdgeS002G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P06AtanUp_exact : rup q11EdgeS002G035082P06AtanRatio = q11EdgeS002G035082P06AtanUp := by
  have hBridge1 : q11EdgeS002G035082P06AtanRatio = N3.frac (-972893700065791639267) (9654503188613166557068) := rfl
  have hInt2 : 0 < (9654503188613166557068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110798858824 : Int)-1) * 9654503188613166557068 < (-972893700065791639267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8308505308278068444907 rfl
  have hInt4 : (-972893700065791639267 : Int) * 1099511627776 ≤ (-110798858824 : Int) * 9654503188613166557068 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345997880335098112160 rfl
  have hBridge5 : (rup q11EdgeS002G035082P06AtanRatio) = N3.frac (-110798858824) 1099511627776 := root129_rup_cert (-110798858824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P06AtanUp = N3.frac (-13849857353) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110798858824 : Int) * 137438953472 = (-13849857353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P06AtanRatio) = q11EdgeS002G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P06AtanH0 : Rat := ((1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G035082P06AtanH1 : Rat := ((490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G035082P06AtanH2 : Rat := ((1215613308728480412065983554581220313669978632711491248247455728468574907893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G035082P06AtanH3 : Rat := ((143555381221133150475256569565667525913980466883999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G035082P06AtanH4 : Rat := ((13187696531708620398342311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P06AtanP1 : Rat := ((12276387116922280380625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082P06AtanP2 : Rat := ((150709680644535339420939253155485794875390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082P06AtanP3 : Rat := ((1850170381860044798302619796224075578424508965421643440070556640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082P06AtanP4 : Rat := ((22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082P06AtanP5 : Rat := ((278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082P06AtanP6 : Rat := ((3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082P06AtanH6_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 6 0 = q11EdgeS002G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P06AtanH5_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 5 1 = q11EdgeS002G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12276387116922280380625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH6)) = q11EdgeS002G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 5 0 q11EdgeS002G035082P06AtanH6 q11EdgeS002G035082P06AtanH5 q11EdgeS002G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b9c9898913e57c3 : q11EdgeS002G035082P06AtanH4 = N3.frac (13187696531708620398342311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanH4_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 4 2 = q11EdgeS002G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH4 = N3.frac (13187696531708620398342311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b9c9898913e57c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12276387116922280380625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12276387116922280380625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH5) = N3.frac (-12276387116922280380625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12276387116922280380625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187696531708620398342311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH5)) = N3.frac (13187696531708620398342311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187696531708620398342311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187696531708620398342311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH5)) = q11EdgeS002G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 4 1 q11EdgeS002G035082P06AtanH5 q11EdgeS002G035082P06AtanH4 q11EdgeS002G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_452b02499fc32e43 : q11EdgeS002G035082P06AtanH3 = N3.frac (143555381221133150475256569565667525913980466883999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanH3_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 3 3 = q11EdgeS002G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH3 = N3.frac (143555381221133150475256569565667525913980466883999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_452b02499fc32e43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH4 = N3.frac (13187696531708620398342311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b9c9898913e57c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12276387116922280380625 : Int) * (13187696531708620398342311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-161897267803748346701175553320641861708122124375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH4) = N3.frac (-161897267803748346701175553320641861708122124375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-161897267803748346701175553320641861708122124375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143555381221133150475256569565667525913980466883999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH4)) = N3.frac (143555381221133150475256569565667525913980466883999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143555381221133150475256569565667525913980466883999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143555381221133150475256569565667525913980466883999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH4)) = q11EdgeS002G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 3 2 q11EdgeS002G035082P06AtanH4 q11EdgeS002G035082P06AtanH3 q11EdgeS002G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d81ee9ee19d1ac4e : q11EdgeS002G035082P06AtanH2 = N3.frac (1215613308728480412065983554581220313669978632711491248247455728468574907893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanH2_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 2 4 = q11EdgeS002G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH2 = N3.frac (1215613308728480412065983554581220313669978632711491248247455728468574907893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d81ee9ee19d1ac4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH3 = N3.frac (143555381221133150475256569565667525913980466883999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_452b02499fc32e43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12276387116922280380625 : Int) * (143555381221133150475256569565667525913980466883999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1762341432587985667048322686724443559693541564662537946163473805442119375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH3) = N3.frac (-1762341432587985667048322686724443559693541564662537946163473805442119375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1762341432587985667048322686724443559693541564662537946163473805442119375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215613308728480412065983554581220313669978632711491248247455728468574907893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH3)) = N3.frac (1215613308728480412065983554581220313669978632711491248247455728468574907893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215613308728480412065983554581220313669978632711491248247455728468574907893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215613308728480412065983554581220313669978632711491248247455728468574907893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH3)) = q11EdgeS002G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 2 3 q11EdgeS002G035082P06AtanH3 q11EdgeS002G035082P06AtanH2 q11EdgeS002G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d1762a0ad0ae73b : q11EdgeS002G035082P06AtanH1 = N3.frac (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanH1_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 1 5 = q11EdgeS002G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH1 = N3.frac (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d1762a0ad0ae73b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH2 = N3.frac (1215613308728480412065983554581220313669978632711491248247455728468574907893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d81ee9ee19d1ac4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12276387116922280380625 : Int) * (1215613308728480412065983554581220313669978632711491248247455728468574907893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2984667912486716715602426000109369597925952539196635417828918861799405448715669164198176071354625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH2) = N3.frac (-2984667912486716715602426000109369597925952539196635417828918861799405448715669164198176071354625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2984667912486716715602426000109369597925952539196635417828918861799405448715669164198176071354625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH2)) = N3.frac (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH2)) = q11EdgeS002G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 1 4 q11EdgeS002G035082P06AtanH2 q11EdgeS002G035082P06AtanH1 q11EdgeS002G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_766b22967c2fa3e4 : q11EdgeS002G035082P06AtanH0 = N3.frac (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanH0_exact : hsum (-q11EdgeS002G035082P06AtanDown ^ 2) 0 6 = q11EdgeS002G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge8 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (-12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P06AtanH0 = N3.frac (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_766b22967c2fa3e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P06AtanH1 = N3.frac (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d1762a0ad0ae73b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12276387116922280380625 : Int) * (490428337385243512317647588125057168875298792125190154439937692545133351206612297891106066010994431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6020688122849817016811904454085558318224745258106242144178324412891212590036568079979744672882632734439017315257435299375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH1) = N3.frac (-6020688122849817016811904454085558318224745258106242144178324412891212590036568079979744672882632734439017315257435299375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6020688122849817016811904454085558318224745258106242144178324412891212590036568079979744672882632734439017315257435299375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH1)) = N3.frac (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P06AtanDown ^ 2)) * q11EdgeS002G035082P06AtanH1)) = q11EdgeS002G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P06AtanDown ^ 2) 0 5 q11EdgeS002G035082P06AtanH1 q11EdgeS002G035082P06AtanH0 q11EdgeS002G035082P06AtanH1_exact hBridge33
theorem q11EdgeS002G035082P06AtanP0_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7bcb0700f9269342 : q11EdgeS002G035082P06AtanP1 = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP1_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP1 = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bcb0700f9269342
  have hBridge2 : q11EdgeS002G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP0 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12276387116922280380625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12276387116922280380625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP0 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 0 q11EdgeS002G035082P06AtanP0 q11EdgeS002G035082P06AtanP1 q11EdgeS002G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8371b4e4e3976139 : q11EdgeS002G035082P06AtanP2 = N3.frac (150709680644535339420939253155485794875390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP2_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP2 = N3.frac (150709680644535339420939253155485794875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8371b4e4e3976139
  have hBridge2 : q11EdgeS002G035082P06AtanP1 = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bcb0700f9269342
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12276387116922280380625 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (150709680644535339420939253155485794875390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP1 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (150709680644535339420939253155485794875390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150709680644535339420939253155485794875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (150709680644535339420939253155485794875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP1 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 1 q11EdgeS002G035082P06AtanP1 q11EdgeS002G035082P06AtanP2 q11EdgeS002G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f42501dba822037a : q11EdgeS002G035082P06AtanP3 = N3.frac (1850170381860044798302619796224075578424508965421643440070556640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP3_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP3 = N3.frac (1850170381860044798302619796224075578424508965421643440070556640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f42501dba822037a
  have hBridge2 : q11EdgeS002G035082P06AtanP2 = N3.frac (150709680644535339420939253155485794875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8371b4e4e3976139
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150709680644535339420939253155485794875390625 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1850170381860044798302619796224075578424508965421643440070556640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP2 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (1850170381860044798302619796224075578424508965421643440070556640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1850170381860044798302619796224075578424508965421643440070556640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1850170381860044798302619796224075578424508965421643440070556640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP2 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 2 q11EdgeS002G035082P06AtanP2 q11EdgeS002G035082P06AtanP3 q11EdgeS002G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b2da428632860a8 : q11EdgeS002G035082P06AtanP4 = N3.frac (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP4_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP4 = N3.frac (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2da428632860a8
  have hBridge2 : q11EdgeS002G035082P06AtanP3 = N3.frac (1850170381860044798302619796224075578424508965421643440070556640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f42501dba822037a
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1850170381860044798302619796224075578424508965421643440070556640625 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP3 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP3 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 3 q11EdgeS002G035082P06AtanP3 q11EdgeS002G035082P06AtanP4 q11EdgeS002G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de36d3a5d1ab4e71 : q11EdgeS002G035082P06AtanP5 = N3.frac (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP5_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP5 = N3.frac (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de36d3a5d1ab4e71
  have hBridge2 : q11EdgeS002G035082P06AtanP4 = N3.frac (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2da428632860a8
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22713407839977829921068084047469878419577089803986876201685897949438299542871246337890625 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP4 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP4 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 4 q11EdgeS002G035082P06AtanP4 q11EdgeS002G035082P06AtanP5 q11EdgeS002G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc04e2a3bb3cbd4d : q11EdgeS002G035082P06AtanP6 = N3.frac (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanP6_exact : (q11EdgeS002G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P06AtanP6 = N3.frac (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc04e2a3bb3cbd4d
  have hBridge2 : q11EdgeS002G035082P06AtanP5 = N3.frac (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de36d3a5d1ab4e71
  have hBridge3 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110798858825 : Int) * (-110798858825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12276387116922280380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P06AtanDown ^ 2) = (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanDown) := pow_two q11EdgeS002G035082P06AtanDown
  have hBridge10 : (q11EdgeS002G035082P06AtanDown ^ 2) = N3.frac (12276387116922280380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278838587388105351396585136030328534090022637475469484271414597891170784172556120096694707945065402984619140625 : Int) * (12276387116922280380625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P06AtanP5 * (q11EdgeS002G035082P06AtanDown ^ 2)) = N3.frac (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P06AtanP5 * (q11EdgeS002G035082P06AtanDown ^ 2)) = q11EdgeS002G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P06AtanDown ^ 2) 5 q11EdgeS002G035082P06AtanP5 q11EdgeS002G035082P06AtanP6 q11EdgeS002G035082P06AtanP5_exact hBridge19
def q11EdgeS002G035082P06AtanSeries : QI := ⟨((-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925 : Rat) / (9009 * 2 ^ 520)), ((-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G035082P06AtanShifted : QI := ⟨((2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G035082P06AtanPositive : QI := ⟨((21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G035082P06AtanValue : QI := ⟨((1568178018643 : Rat) / 1099511627776), ((1568178018645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a5781d58250a960e : q11EdgeS002G035082P06AtanSeries.lo = N3.frac (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c9d25718fb15e64 : q11EdgeS002G035082P06AtanSeries.hi = N3.frac (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanSeries_exact : atser q11EdgeS002G035082P06AtanRatio = q11EdgeS002G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P06AtanRatio q11EdgeS002G035082P06AtanDown q11EdgeS002G035082P06AtanUp q11EdgeS002G035082P06AtanH0 q11EdgeS002G035082P06AtanP6 q11EdgeS002G035082P06AtanSeries
    q11EdgeS002G035082P06AtanDown_exact q11EdgeS002G035082P06AtanUp_exact q11EdgeS002G035082P06AtanH0_exact q11EdgeS002G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06AtanDown = N3.frac (-110798858825) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P06AtanUp = N3.frac (-13849857353) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G035082P06AtanH0 = N3.frac (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_766b22967c2fa3e4
  have hBridge7 : q11EdgeS002G035082P06AtanP6 = N3.frac (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc04e2a3bb3cbd4d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-110798858825 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110798858824 rfl
  have hBridge11 : q11EdgeS002G035082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-110798858825 : Int) * (1783478477391377835614740081744001670592261369172545652247468609669777589467634379798364485150252884450641880861856577610193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-197607380033913227080511643406222600890516121580450092789234818446420717004573228553995418556056678257295707438245316270029430088003225 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) = N3.frac (-197607380033913227080511643406222600890516121580450092789234818446420717004573228553995418556056678257295707438245316270029430088003225) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G035082P06AtanDown) = N3.frac (110798858825) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-110798858825) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (110798858825 : Int) * (3423130441912143986044929498443474515733189492816536708866501201699902491121834986695556370924136556025724495590915739536285400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) = N3.frac (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat)) = N3.frac (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-197607380033913227080511643406222600890516121580450092789234818446420717004573228553995418556056678257295707438245316270029430088003225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) - (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat))) = N3.frac (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-197607380033913227080511643406222600890516121580450092789234818446420717004573228553995418556056678257295707438245316270029430088003225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (379278946572983504562864913605116590111206903981552802431129592418840346130074010565826703596852741056115951455322207977351357042789459228515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3105604630301911897171370632565058960929711906403121685608390309247503179826450469719568642233349901143592105103189465776212629888279289089329061972609539100675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) + (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat))) = N3.frac (-3105604630301911897171370632565058960929711906403121685608390309247503179826450469719568642233349901143592105103189465776212629888279289089329061972609539100675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13849857353 : Int) * 1099511627776 - (-110798858825 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G035082P06AtanUp - q11EdgeS002G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3105604630301911897171370632565058960929711906403121685608390309247503179826450469719568642233349901143592105103189465776212629888279289089329061972609539100675 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) + (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P06AtanUp - q11EdgeS002G035082P06AtanDown)) = N3.frac (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G035082P06AtanSeries.lo = N3.frac (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5781d58250a960e
  have hBridge53 : q11EdgeS002G035082P06AtanSeries.hi = N3.frac (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c9d25718fb15e64
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) - (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat))) = q11EdgeS002G035082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G035082P06AtanDown * q11EdgeS002G035082P06AtanH0) + (((-q11EdgeS002G035082P06AtanDown) * q11EdgeS002G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P06AtanUp - q11EdgeS002G035082P06AtanDown)) = q11EdgeS002G035082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_356f3300d03f733c : q11EdgeS002G035082P06AtanShifted.lo = N3.frac (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_440730df5a701d8b : q11EdgeS002G035082P06AtanShifted.hi = N3.frac (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanShifted_exact : atanS q11EdgeS002G035082P06AtanReduced = q11EdgeS002G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P06AtanReduced q11EdgeS002G035082P06AtanRatio q11EdgeS002G035082P06AtanIndex q11EdgeS002G035082P06AtanSeries q11EdgeS002G035082P06AtanShifted
    q11EdgeS002G035082P06AtanIndex_exact q11EdgeS002G035082P06AtanRatio_exact q11EdgeS002G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G035082P06AtanSeries.lo = N3.frac (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5781d58250a960e
  have hBridge9 : q11EdgeS002G035082P06AtanSeries.hi = N3.frac (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c9d25718fb15e64
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3105604630302437577791320787702383091699968597997015818377308741431672725441542982439304924811994136954777343002293242484929706468535898070190368163100261756925 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G035082P06AtanSeries.lo) = N3.frac (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3105604630273788064481573858552542151486505271154632564941121584149413034777185495724541373761686063461093105935010584953739877622614198276434353810285170905091 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G035082P06AtanSeries.hi) = N3.frac (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G035082P06AtanShifted.lo = N3.frac (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_356f3300d03f733c
  have hBridge21 : q11EdgeS002G035082P06AtanShifted.hi = N3.frac (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440730df5a701d8b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G035082P06AtanSeries.lo) = q11EdgeS002G035082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G035082P06AtanSeries.hi) = q11EdgeS002G035082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G035082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_07ae4aad1e3943dd : q11EdgeS002G035082P06AtanPositive.lo = N3.frac (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24496ae5816270f6 : q11EdgeS002G035082P06AtanPositive.hi = N3.frac (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P06AtanPositive_exact : atanP q11EdgeS002G035082P06AtanMagnitude = q11EdgeS002G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P06AtanMagnitude q11EdgeS002G035082P06AtanReduced q11EdgeS002G035082P06AtanShifted q11EdgeS002G035082P06AtanPositive
    q11EdgeS002G035082P06AtanReduced_exact q11EdgeS002G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06AtanMagnitude = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt7 : (1 : Int) * 338995787550000000000 < (2328876850265791639267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989881062715791639266 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P06AtanShifted.lo = N3.frac (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_356f3300d03f733c
  have hBridge24 : q11EdgeS002G035082P06AtanShifted.hi = N3.frac (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440730df5a701d8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2131339760010280172121137702821100565400783283039755591174086490154884010882575744286970854107629928325664838629419432887984881793603154774498146437980591693378652459002848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P06AtanShifted.hi) = N3.frac (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2131339759996619019581125395048484368226837249971428867631602445173284809156810416824504561922067052164444108386689434482060899499879308890264458873748462550645326776899378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P06AtanShifted.lo) = N3.frac (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P06AtanPositive.lo = N3.frac (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07ae4aad1e3943dd
  have hBridge46 : q11EdgeS002G035082P06AtanPositive.hi = N3.frac (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24496ae5816270f6
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P06AtanShifted.hi) = q11EdgeS002G035082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P06AtanShifted.lo) = q11EdgeS002G035082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P06AtanValue_exact : atanI q11EdgeS002G035082P06AtanArgument = q11EdgeS002G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P06AtanArgument q11EdgeS002G035082P06AtanMagnitude q11EdgeS002G035082P06AtanPositive q11EdgeS002G035082P06AtanValue
    q11EdgeS002G035082P06AtanMagnitude_exact q11EdgeS002G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06AtanArgument = N3.frac (2328876850265791639267) (338995787550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt7 : (0 : Int) * 338995787550000000000 ≤ (2328876850265791639267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328876850265791639267 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P06AtanPositive.lo = N3.frac (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07ae4aad1e3943dd
  have hBridge10 : q11EdgeS002G035082P06AtanPositive.hi = N3.frac (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24496ae5816270f6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568178018643 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3444918651788886665449235498201101721018952802322960447708622446425772517393124977461641667779047483577212234905146757587381115684291548843968423229264297672957197164899991552 rfl
  have hInt13 : (21030033218450216757851830925044297891528649530892170966713695836517733143302125908321635093592257423161011987368433661522244333666128940632605625540634352450106267273143164127 : Int) * 1099511627776 < ((1568178018643 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11300069341479284388025177491158818660140911294078024896518863521163262168511731555010048463102987792308956833747447582273638016426649204164749929297079894327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P06AtanPositive.lo) = N3.frac (1568178018643) 1099511627776 := root129_rdn_cert (1568178018643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568178018645 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3720526806147313852197666767149838007478949469833551169272012631164575296446346438008286599125598606330400767743190358609649408704057201747023231744441894813317128443444330495 rfl
  have hInt17 : (21030033218463877910465568172783254943969967628907297292161979201981337271749028665622046559207344581984591168265573836307599161303115758216144408765421185357883184717878354721 : Int) * 1099511627776 ≤ (1568178018645 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11024461187120857201276746222210082373680914626567434174955473336424459389458510094463403531756436669555768300909403981251369723406883551261695120781902297186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G035082P06AtanPositive.hi) = N3.frac (1568178018645) 1099511627776 := root129_rup_cert (1568178018645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P06AtanValue.lo = N3.frac (1568178018643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P06AtanValue.hi = N3.frac (1568178018645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568178018643 : Int) * 1099511627776 = (1568178018643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P06AtanPositive.lo) = q11EdgeS002G035082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568178018645 : Int) * 1099511627776 = (1568178018645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P06AtanPositive.hi) = q11EdgeS002G035082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P06 : EV := ⟨⟨((-693894264797 : Rat) / 1099511627776), ((-346947132397 : Rat) / 549755813888)⟩, ⟨((92684965043 : Rat) / 274877906944), ((370739860173 : Rat) / 1099511627776)⟩, ⟨((1568178018643 : Rat) / 1099511627776), ((1568178018645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P06AtU_exact : edge q11EdgeS002G035082P06U q11EdgeS002G035082Y = q11EdgeS002G035082P06 := by
  refine q11Edge082_exact q11EdgeS002G035082P06U q11EdgeS002G035082Y q11EdgeS002G035082P06LogArgument q11EdgeS002G035082P06AtanArgument q11EdgeS002G035082P06LogValue q11EdgeS002G035082P06AtanValue q11EdgeS002G035082P06
    q11EdgeS002G035082P06LogArgument_exact q11EdgeS002G035082P06AtanArgument_exact q11EdgeS002G035082P06LogValue_exact q11EdgeS002G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P06U = N3.frac (6986630550797374917801) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (6986630550797374917801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6986630550797374917801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P06LogValue.lo = N3.frac (92684965043) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G035082P06LogValue.hi = N3.frac (370739860173) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (92684965043 : Int) * (274877906944 : Int) = (92684965043 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) = N3.frac (92684965043) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (370739860173 : Int) * (1099511627776 : Int) = (370739860173 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) = N3.frac (370739860173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P06AtanValue.lo = N3.frac (1568178018643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P06AtanValue.hi = N3.frac (1568178018645) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((92684965043 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182192941901 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-182192941901) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6986630550797374917801 : Int) * (-182192941901 : Int) * (1385232048401116077504101089280000 : Int) = (-1272914774025177757622232243679701 : Int) * 5039444834987502245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1272914774025177757622232243679701) (1385232048401116077504101089280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1568178018643 : Int) * (8657700302506975484400631808 : Int) = (2491901917727261096693671875 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.lo) = N3.frac (2491901917727261096693671875) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1272914774025177757622232243679701 : Int) * 8657700302506975484400631808 + (2491901917727261096693671875 : Int) * 1385232048401116077504101089280000) * (1385232048401116077504101089280000 : Int) = (-874210467188815982151244743679701 : Int) * 1385232048401116077504101089280000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.lo)) = N3.frac (-874210467188815982151244743679701) (1385232048401116077504101089280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((370739860173 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728771767603 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-728771767603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6986630550797374917801 : Int) * (-728771767603 : Int) * (5540928193604464310016404357120000 : Int) = (-5091659096093724399938131599801003 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5091659096093724399938131599801003) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1568178018645 : Int) * (8657700302506975484400631808 : Int) = (2491901917730439182201953125 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.hi) = N3.frac (2491901917730439182201953125) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5091659096093724399938131599801003 : Int) * 8657700302506975484400631808 + (2491901917730439182201953125 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (-3496841868746243323328881599801003 : Int) * 5540928193604464310016404357120000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.hi)) = N3.frac (-3496841868746243323328881599801003) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385232048401116077504101089280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-693894264797 : Int) * 1385232048401116077504101089280000 ≤ (-874210467188815982151244743679701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942260676725425750480523597185024 rfl
  have hInt80 : (-874210467188815982151244743679701 : Int) * 1099511627776 < ((-693894264797 : Int)+1) * 1385232048401116077504101089280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442971371675690327023577492094975 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.lo))) = N3.frac (-693894264797) 1099511627776 := root129_rdn_cert (-693894264797 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-693894264794 : Int)-1) * 5540928193604464310016404357120000 < (-3496841868746243323328881599801003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2605446710339372982441217382940671 rfl
  have hInt84 : (-3496841868746243323328881599801003 : Int) * 1099511627776 ≤ (-693894264794 : Int) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2935481483265091327575186974179328 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.hi))) = N3.frac (-693894264794) 1099511627776 := root129_rup_cert (-693894264794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P06.g.lo = N3.frac (-693894264797) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-693894264797 : Int) * 1099511627776 = (-693894264797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.lo))) = q11EdgeS002G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P06.g.hi = N3.frac (-346947132397) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-693894264794 : Int) * 549755813888 = (-346947132397 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P06AtanValue.hi))) = q11EdgeS002G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P06.l.lo = N3.frac (92684965043) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92684965043 : Int) * 274877906944 = (92684965043 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.lo) = q11EdgeS002G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P06.l.hi = N3.frac (370739860173) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (370739860173 : Int) * 1099511627776 = (370739860173 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P06LogValue.hi) = q11EdgeS002G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P06.a.lo = N3.frac (1568178018643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1568178018643 : Int) * 1099511627776 = (1568178018643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P06AtanValue.lo = q11EdgeS002G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P06.a.hi = N3.frac (1568178018645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1568178018645 : Int) * 1099511627776 = (1568178018645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P06AtanValue.hi = q11EdgeS002G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P06_exact : edge (q11EdgeS002G035082X - pinnedEdge 6) q11EdgeS002G035082Y = q11EdgeS002G035082P06 := by
  rw [q11EdgeS002G035082P06U_exact]
  exact q11EdgeS002G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
