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
def q11EdgeS002G035082F04U : Rat := ((34703577143228637265301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082F04LogArgument : Rat := ((1205372529831810907012350396229170319858620601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082F04AtanArgument : Rat := ((34703577143228637265301 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082F04U_exact : q11EdgeS002G035082X + frequencyEdge 4 = q11EdgeS002G035082F04U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 2 + (9 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (34703577143228637265301 : Int) * 5039444834987502245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G035082X + frequencyEdge 4) = N3.frac (34703577143228637265301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082F04U = N3.frac (34703577143228637265301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34703577143228637265301 : Int) * 5039444834987502245000 = (34703577143228637265301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X + frequencyEdge 4) = q11EdgeS002G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082F04LogArgument_exact : q11EdgeS002G035082F04U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082F04LogArgument := by
  have hBridge1 : q11EdgeS002G035082F04U = N3.frac (34703577143228637265301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34703577143228637265301 : Int) * (34703577143228637265301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (1204338266536021104397327896229170319858620601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082F04U * q11EdgeS002G035082F04U) = N3.frac (1204338266536021104397327896229170319858620601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04U ^ 2) = (q11EdgeS002G035082F04U * q11EdgeS002G035082F04U) := pow_two q11EdgeS002G035082F04U
  have hBridge8 : (q11EdgeS002G035082F04U ^ 2) = N3.frac (1204338266536021104397327896229170319858620601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1204338266536021104397327896229170319858620601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082F04U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082F04LogArgument = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 = (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082F04U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082F04AtanArgument_exact : q11EdgeS002G035082F04U / q11EdgeS002G035082Y = q11EdgeS002G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G035082F04U = N3.frac (34703577143228637265301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34703577143228637265301 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (34703577143228637265301 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082F04U / q11EdgeS002G035082Y) = N3.frac (34703577143228637265301) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082F04AtanArgument = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34703577143228637265301 : Int) * 1016987362650000000000 = (34703577143228637265301 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082F04U / q11EdgeS002G035082Y) = q11EdgeS002G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082F04LogK : Int := 6
def q11EdgeS002G035082F04LogDown : Rat := ((407704735375 : Rat) / 549755813888)
def q11EdgeS002G035082F04LogUp : Rat := ((815409470751 : Rat) / 1099511627776)
def q11EdgeS002G035082F04LogY : Rat := ((-142051078513 : Rat) / 957460549263)
theorem q11EdgeS002G035082F04LogK_exact : logRed q11EdgeS002G035082F04LogArgument = q11EdgeS002G035082F04LogK := by
  have hBridge1 : q11EdgeS002G035082F04LogArgument = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3508913225646752661173157770361492330260599 : Int) * 1205372529831810907012350396229170319858620601 + (166543822050685863085240687625424566816925080 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082F04LogArgument.num = (1205372529831810907012350396229170319858620601 : Int) ∧ q11EdgeS002G035082F04LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (-3508913225646752661173157770361492330260599) (166543822050685863085240687625424566816925080) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1205372529831810907012350396229170319858620601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1205372529831810907012350396229170319858620601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1205372529831810907012350396229170319858620601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1205372529831810907012350396229170319858620601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082F04LogArgument / pow2z (5 : Int)) = N3.frac (1205372529831810907012350396229170319858620601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (812672135836230839399438891004161280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812672135836230839399438891004161280799999999 rfl
  have hInt41 : (4 : Int) * 812672135836230839399438891004161280800000000 < (1205372529831810907012350396229170319858620601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365429046150509363439295624670865836375861802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1205372529831810907012350396229170319858620601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G035082F04LogDown_exact : rdn (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK) = q11EdgeS002G035082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogArgument = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625344271672461678798877782008322561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205372529831810907012350396229170319858620601 : Int) * 1 * (1625344271672461678798877782008322561600000000 : Int) = (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK) = N3.frac (1205372529831810907012350396229170319858620601) (1625344271672461678798877782008322561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1625344271672461678798877782008322561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815409470750 : Int) * 1625344271672461678798877782008322561600000000 ≤ (1205372529831810907012350396229170319858620601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 863335015930929172273458672158241991517413376 rfl
  have hInt18 : (1205372529831810907012350396229170319858620601 : Int) * 1099511627776 < ((815409470750 : Int)+1) * 1625344271672461678798877782008322561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762009255741532506525419109850080570082586623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK)) = N3.frac (815409470750) 1099511627776 := root129_rdn_cert (815409470750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F04LogDown = N3.frac (407704735375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815409470750 : Int) * 549755813888 = (407704735375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK)) = q11EdgeS002G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F04LogUp_exact : rup (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK) = q11EdgeS002G035082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogArgument = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625344271672461678798877782008322561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205372529831810907012350396229170319858620601 : Int) * 1 * (1625344271672461678798877782008322561600000000 : Int) = (1205372529831810907012350396229170319858620601 : Int) * 25396004244882213731232465343880040025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK) = N3.frac (1205372529831810907012350396229170319858620601) (1625344271672461678798877782008322561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1625344271672461678798877782008322561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815409470751 : Int)-1) * 1625344271672461678798877782008322561600000000 < (1205372529831810907012350396229170319858620601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863335015930929172273458672158241991517413375 rfl
  have hInt18 : (1205372529831810907012350396229170319858620601 : Int) * 1099511627776 ≤ (815409470751 : Int) * 1625344271672461678798877782008322561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762009255741532506525419109850080570082586624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK)) = N3.frac (815409470751) 1099511627776 := root129_rup_cert (815409470751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F04LogUp = N3.frac (815409470751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815409470751 : Int) * 1099511627776 = (815409470751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082F04LogArgument / pow2z q11EdgeS002G035082F04LogK)) = q11EdgeS002G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F04LogY_exact : logCoordinate q11EdgeS002G035082F04LogDown = q11EdgeS002G035082F04LogY := by
  have hBridge1 : q11EdgeS002G035082F04LogDown = N3.frac (407704735375) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407704735375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142051078513 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082F04LogDown - (1 : Rat)) = N3.frac (-142051078513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407704735375 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957460549263 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082F04LogDown + (1 : Rat)) = N3.frac (957460549263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142051078513 : Int) * 549755813888 * (957460549263 : Int) = (-142051078513 : Int) * 549755813888 * (957460549263 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082F04LogDown - (1 : Rat)) / (q11EdgeS002G035082F04LogDown + (1 : Rat))) = N3.frac (-142051078513) (957460549263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082F04LogDown = ((q11EdgeS002G035082F04LogDown - (1 : Rat)) / (q11EdgeS002G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082F04LogDown = N3.frac (-142051078513) (957460549263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt23 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142051078513 : Int) * 957460549263 = (-142051078513 : Int) * 957460549263 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082F04LogDown = q11EdgeS002G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082F04LogH0 : Rat := ((83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196 : Rat) / 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955)
def q11EdgeS002G035082F04LogH1 : Rat := ((30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889 : Rat) / 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195)
def q11EdgeS002G035082F04LogH2 : Rat := ((20090325982310674324297170775262928908921175338894453554363309491591102496 : Rat) / 98870061909359616553791922937248379303371324216651284530754101608351462155)
def q11EdgeS002G035082F04LogH3 : Rat := ((3135153364415560314666187079087429071843560318077 : Rat) / 21570143018708946797916030959520048104413596372399)
def q11EdgeS002G035082F04LogH4 : Rat := ((380209048796497057810940 : Rat) / 3361345912448354049424953)
def q11EdgeS002G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F04LogP1 : Rat := ((20178508906706490291169 : Rat) / 916730703395005649843169)
def q11EdgeS002G035082F04LogP2 : Rat := ((407172221698033158101211527833744058399386561 : Rat) / 840395182547101823295429777643638237834295962561)
def q11EdgeS002G035082F04LogP3 : Rat := ((8216128302097231744891974929244612913207527013717218617571875579809 : Rat) / 770416066826178830289287711199338020545750578311568450888992999545595809)
def q11EdgeS002G035082F04LogP4 : Rat := ((165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721 : Rat) / 706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721)
def q11EdgeS002G035082F04LogP5 : Rat := ((3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849 : Rat) / 647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849)
def q11EdgeS002G035082F04LogP6 : Rat := ((67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481 : Rat) / 593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481)
theorem q11EdgeS002G035082F04LogH6_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 6 0 = q11EdgeS002G035082F04LogH6 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082F04LogH5_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 5 1 = q11EdgeS002G035082F04LogH5 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 916730703395005649843169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH6)) = q11EdgeS002G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 5 0 q11EdgeS002G035082F04LogH6 q11EdgeS002G035082F04LogH5 q11EdgeS002G035082F04LogH6_exact hBridge32
theorem q11EdgeS002G035082F04LogH4_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 4 2 = q11EdgeS002G035082F04LogH4 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH4 = N3.frac (380209048796497057810940) (3361345912448354049424953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10084037737345062148274859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (1 : Int) * (10084037737345062148274859 : Int) = (20178508906706490291169 : Int) * 916730703395005649843169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH5) = N3.frac (20178508906706490291169) (10084037737345062148274859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10084037737345062148274859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3361345912448354049424953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10084037737345062148274859 + (20178508906706490291169 : Int) * 9) * (3361345912448354049424953 : Int) = (380209048796497057810940 : Int) * 9 * 10084037737345062148274859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH5)) = N3.frac (380209048796497057810940) (3361345912448354049424953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3361345912448354049424953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3361345912448354049424953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380209048796497057810940 : Int) * 3361345912448354049424953 = (380209048796497057810940 : Int) * 3361345912448354049424953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH5)) = q11EdgeS002G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 4 1 q11EdgeS002G035082F04LogH5 q11EdgeS002G035082F04LogH4 q11EdgeS002G035082F04LogH5_exact hBridge32
theorem q11EdgeS002G035082F04LogH3_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 3 3 = q11EdgeS002G035082F04LogH3 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH3 = N3.frac (3135153364415560314666187079087429071843560318077) (21570143018708946797916030959520048104413596372399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH4 = N3.frac (380209048796497057810940) (3361345912448354049424953) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3361345912448354049424953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3081449002672706685416575851360006872059085196057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (380209048796497057810940 : Int) * (3081449002672706685416575851360006872059085196057 : Int) = (7672051677550518464230175389631742826353588860 : Int) * 916730703395005649843169 * 3361345912448354049424953 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH4) = N3.frac (7672051677550518464230175389631742826353588860) (3081449002672706685416575851360006872059085196057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3081449002672706685416575851360006872059085196057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21570143018708946797916030959520048104413596372399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3081449002672706685416575851360006872059085196057 + (7672051677550518464230175389631742826353588860 : Int) * 7) * (21570143018708946797916030959520048104413596372399 : Int) = (3135153364415560314666187079087429071843560318077 : Int) * 7 * 3081449002672706685416575851360006872059085196057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH4)) = N3.frac (3135153364415560314666187079087429071843560318077) (21570143018708946797916030959520048104413596372399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21570143018708946797916030959520048104413596372399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21570143018708946797916030959520048104413596372399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3135153364415560314666187079087429071843560318077 : Int) * 21570143018708946797916030959520048104413596372399 = (3135153364415560314666187079087429071843560318077 : Int) * 21570143018708946797916030959520048104413596372399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH4)) = q11EdgeS002G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 3 2 q11EdgeS002G035082F04LogH4 q11EdgeS002G035082F04LogH3 q11EdgeS002G035082F04LogH4_exact hBridge32
theorem q11EdgeS002G035082F04LogH2_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 2 4 = q11EdgeS002G035082F04LogH2 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH2 = N3.frac (20090325982310674324297170775262928908921175338894453554363309491591102496) (98870061909359616553791922937248379303371324216651284530754101608351462155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH3 = N3.frac (3135153364415560314666187079087429071843560318077) (21570143018708946797916030959520048104413596372399) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21570143018708946797916030959520048104413596372399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19774012381871923310758384587449675860674264843330256906150820321670292431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (3135153364415560314666187079087429071843560318077 : Int) * (19774012381871923310758384587449675860674264843330256906150820321670292431 : Int) = (63262720087750202707757237562650609649382099112839329642497833984162013 : Int) * 916730703395005649843169 * 21570143018708946797916030959520048104413596372399 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH3) = N3.frac (63262720087750202707757237562650609649382099112839329642497833984162013) (19774012381871923310758384587449675860674264843330256906150820321670292431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19774012381871923310758384587449675860674264843330256906150820321670292431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98870061909359616553791922937248379303371324216651284530754101608351462155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19774012381871923310758384587449675860674264843330256906150820321670292431 + (63262720087750202707757237562650609649382099112839329642497833984162013 : Int) * 5) * (98870061909359616553791922937248379303371324216651284530754101608351462155 : Int) = (20090325982310674324297170775262928908921175338894453554363309491591102496 : Int) * 5 * 19774012381871923310758384587449675860674264843330256906150820321670292431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH3)) = N3.frac (20090325982310674324297170775262928908921175338894453554363309491591102496) (98870061909359616553791922937248379303371324216651284530754101608351462155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98870061909359616553791922937248379303371324216651284530754101608351462155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98870061909359616553791922937248379303371324216651284530754101608351462155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20090325982310674324297170775262928908921175338894453554363309491591102496 : Int) * 98870061909359616553791922937248379303371324216651284530754101608351462155 = (20090325982310674324297170775262928908921175338894453554363309491591102496 : Int) * 98870061909359616553791922937248379303371324216651284530754101608351462155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH3)) = q11EdgeS002G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 2 3 q11EdgeS002G035082F04LogH3 q11EdgeS002G035082F04LogH2 q11EdgeS002G035082F04LogH3_exact hBridge32
theorem q11EdgeS002G035082F04LogH1_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 1 5 = q11EdgeS002G035082F04LogH1 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH1 = N3.frac (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889) (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH2 = N3.frac (20090325982310674324297170775262928908921175338894453554363309491591102496) (98870061909359616553791922937248379303371324216651284530754101608351462155) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98870061909359616553791922937248379303371324216651284530754101608351462155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (20090325982310674324297170775262928908921175338894453554363309491591102496 : Int) * (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) = (405392821772692760564618786926035375992609223535264767887568640477886675319019488735488762657824 : Int) * 916730703395005649843169 * 98870061909359616553791922937248379303371324216651284530754101608351462155 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH2) = N3.frac (405392821772692760564618786926035375992609223535264767887568640477886675319019488735488762657824) (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 + (405392821772692760564618786926035375992609223535264767887568640477886675319019488735488762657824 : Int) * 3) * (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) = (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889 : Int) * 3 * 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH2)) = N3.frac (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889) (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889 : Int) * 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 = (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889 : Int) * 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH2)) = q11EdgeS002G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 1 4 q11EdgeS002G035082F04LogH2 q11EdgeS002G035082F04LogH1 q11EdgeS002G035082F04LogH2_exact hBridge32
theorem q11EdgeS002G035082F04LogH0_exact : hsum (q11EdgeS002G035082F04LogY ^ 2) 0 6 = q11EdgeS002G035082F04LogH0 := by
  have hBridge1 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt2 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge6 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge8 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F04LogH0 = N3.frac (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196) (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F04LogH1 = N3.frac (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889) (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195) := rfl
  have hInt19 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20178508906706490291169 : Int) * (30617799954731024966467636310679399411066012067260195738808663976724985963372773886284424625580889 : Int) * (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) = (617821549090297562525347667503450772765473765287247404720932199183901372060738824434615162548577966959173710075371869241 : Int) * 916730703395005649843169 * 90637221398874996617709052571260092105220208531174792912763286008741297864161263192646807588769195 := rfl
  have hBridge23 : ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH1) = N3.frac (617821549090297562525347667503450772765473765287247404720932199183901372060738824434615162548577966959173710075371869241) (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 + (617821549090297562525347667503450772765473765287247404720932199183901372060738824434615162548577966959173710075371869241 : Int) * 1) * (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) = (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196 : Int) * 1 * 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH1)) = N3.frac (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196) (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196 : Int) * 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 = (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196 : Int) * 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F04LogY ^ 2) * q11EdgeS002G035082F04LogH1)) = q11EdgeS002G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 0 5 q11EdgeS002G035082F04LogH1 q11EdgeS002G035082F04LogH0 q11EdgeS002G035082F04LogH1_exact hBridge32
theorem q11EdgeS002G035082F04LogP0_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F04LogP0 := by
  have hBridge1 : q11EdgeS002G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082F04LogP1_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F04LogP1 := by
  have hBridge1 : q11EdgeS002G035082F04LogP1 = N3.frac (20178508906706490291169) (916730703395005649843169) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20178508906706490291169 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 1 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP0 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20178508906706490291169 : Int) * 916730703395005649843169 = (20178508906706490291169 : Int) * 916730703395005649843169 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP0 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 0 q11EdgeS002G035082F04LogP0 q11EdgeS002G035082F04LogP1 q11EdgeS002G035082F04LogP0_exact hBridge19
theorem q11EdgeS002G035082F04LogP2_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F04LogP2 := by
  have hBridge1 : q11EdgeS002G035082F04LogP2 = N3.frac (407172221698033158101211527833744058399386561) (840395182547101823295429777643638237834295962561) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP1 = N3.frac (20178508906706490291169) (916730703395005649843169) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840395182547101823295429777643638237834295962561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20178508906706490291169 : Int) * (20178508906706490291169 : Int) * (840395182547101823295429777643638237834295962561 : Int) = (407172221698033158101211527833744058399386561 : Int) * 916730703395005649843169 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP1 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (407172221698033158101211527833744058399386561) (840395182547101823295429777643638237834295962561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840395182547101823295429777643638237834295962561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840395182547101823295429777643638237834295962561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407172221698033158101211527833744058399386561 : Int) * 840395182547101823295429777643638237834295962561 = (407172221698033158101211527833744058399386561 : Int) * 840395182547101823295429777643638237834295962561 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP1 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 1 q11EdgeS002G035082F04LogP1 q11EdgeS002G035082F04LogP2 q11EdgeS002G035082F04LogP1_exact hBridge19
theorem q11EdgeS002G035082F04LogP3_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F04LogP3 := by
  have hBridge1 : q11EdgeS002G035082F04LogP3 = N3.frac (8216128302097231744891974929244612913207527013717218617571875579809) (770416066826178830289287711199338020545750578311568450888992999545595809) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP2 = N3.frac (407172221698033158101211527833744058399386561) (840395182547101823295429777643638237834295962561) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (840395182547101823295429777643638237834295962561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (770416066826178830289287711199338020545750578311568450888992999545595809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407172221698033158101211527833744058399386561 : Int) * (20178508906706490291169 : Int) * (770416066826178830289287711199338020545750578311568450888992999545595809 : Int) = (8216128302097231744891974929244612913207527013717218617571875579809 : Int) * 840395182547101823295429777643638237834295962561 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP2 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (8216128302097231744891974929244612913207527013717218617571875579809) (770416066826178830289287711199338020545750578311568450888992999545595809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (770416066826178830289287711199338020545750578311568450888992999545595809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (770416066826178830289287711199338020545750578311568450888992999545595809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8216128302097231744891974929244612913207527013717218617571875579809 : Int) * 770416066826178830289287711199338020545750578311568450888992999545595809 = (8216128302097231744891974929244612913207527013717218617571875579809 : Int) * 770416066826178830289287711199338020545750578311568450888992999545595809 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP2 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 2 q11EdgeS002G035082F04LogP2 q11EdgeS002G035082F04LogP3 q11EdgeS002G035082F04LogP2_exact hBridge19
theorem q11EdgeS002G035082F04LogP4_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F04LogP4 := by
  have hBridge1 : q11EdgeS002G035082F04LogP4 = N3.frac (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721) (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP3 = N3.frac (8216128302097231744891974929244612913207527013717218617571875579809) (770416066826178830289287711199338020545750578311568450888992999545595809) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (770416066826178830289287711199338020545750578311568450888992999545595809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8216128302097231744891974929244612913207527013717218617571875579809 : Int) * (20178508906706490291169 : Int) * (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 : Int) = (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721 : Int) * 770416066826178830289287711199338020545750578311568450888992999545595809 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP3 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721) (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721 : Int) * 706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 = (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721 : Int) * 706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP3 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 3 q11EdgeS002G035082F04LogP3 q11EdgeS002G035082F04LogP4 q11EdgeS002G035082F04LogP3_exact hBridge19
theorem q11EdgeS002G035082F04LogP5_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F04LogP5 := by
  have hBridge1 : q11EdgeS002G035082F04LogP5 = N3.frac (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849) (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP4 = N3.frac (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721) (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165789218122512264118679170966488742817894163622805163125866610320457002317118701107406721 : Int) * (20178508906706490291169 : Int) * (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 : Int) = (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849 : Int) * 706264062848376597021109500555273444975741884658504879839713916951230892448009843059585513678721 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP4 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849) (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849 : Int) * 647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 = (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849 : Int) * 647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP4 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 4 q11EdgeS002G035082F04LogP4 q11EdgeS002G035082F04LogP5 q11EdgeS002G035082F04LogP4_exact hBridge19
theorem q11EdgeS002G035082F04LogP6_exact : (q11EdgeS002G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F04LogP6 := by
  have hBridge1 : q11EdgeS002G035082F04LogP6 = N3.frac (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481) (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481) := rfl
  have hBridge2 : q11EdgeS002G035082F04LogP5 = N3.frac (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849) (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849) := rfl
  have hBridge3 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hInt4 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge8 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge10 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge9.trans hBridge8
  have hInt11 : (647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3345379214521018793597046433294968803167431079883170014039383542904723178966797074519124681081264083061797546849 : Int) * (20178508906706490291169 : Int) * (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 : Int) = (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481 : Int) * 647453951117606755302209168194552387470437199848334161157158638981965625518406258041061226013945751335232224077902506849 * 916730703395005649843169 := rfl
  have hBridge15 : (q11EdgeS002G035082F04LogP5 * (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481) (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481 : Int) * 593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 = (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481 : Int) * 593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 := rfl
  have hBridge19 : (q11EdgeS002G035082F04LogP5 * (q11EdgeS002G035082F04LogY ^ 2)) = q11EdgeS002G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04LogY ^ 2) 5 q11EdgeS002G035082F04LogP5 q11EdgeS002G035082F04LogP6 q11EdgeS002G035082F04LogP5_exact hBridge19
def q11EdgeS002G035082F04LogPositive : QI := ⟨((4244062219957 : Rat) / 1099511627776), ((4244062220035 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F04LogPositive_exact : logPos q11EdgeS002G035082F04LogArgument q11EdgeS002G035082F04LogK = q11EdgeS002G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082F04LogArgument q11EdgeS002G035082F04LogK q11EdgeS002G035082F04LogDown q11EdgeS002G035082F04LogUp q11EdgeS002G035082F04LogY q11EdgeS002G035082F04LogH0 q11EdgeS002G035082F04LogP6 q11EdgeS002G035082F04LogPositive
    q11EdgeS002G035082F04LogDown_exact q11EdgeS002G035082F04LogUp_exact q11EdgeS002G035082F04LogY_exact q11EdgeS002G035082F04LogH0_exact q11EdgeS002G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04LogDown = N3.frac (407704735375) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082F04LogUp = N3.frac (815409470751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F04LogY = N3.frac (-142051078513) (957460549263) := rfl
  have hBridge7 : q11EdgeS002G035082F04LogH0 = N3.frac (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196) (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955) := rfl
  have hBridge8 : q11EdgeS002G035082F04LogP6 = N3.frac (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481) (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407704735375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407704735374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957460549263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957460549262 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142051078513 : Int) * 1 < (0 : Int) * 957460549263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142051078512 rfl
  have hBridge16 : q11EdgeS002G035082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082F04LogY) = N3.frac (142051078513) (957460549263) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142051078513) (957460549263))
  have hInt18 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142051078513 : Int) * (83707745275849831159642190919137673831471581079156798086556290868536156646922875273037472501004949388313975800072860248196 : Int) * (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) = (-11890775496325949208856126699241761339690555094203547592831095843960494549231308175265952318231332536960979901071331862236966662612548 : Int) * 957460549263 * 83089923726759533597116843251634223058706107313869550681835358669352255274862136448602857338456371421354802089997488378955 := rfl
  have hBridge22 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0) = N3.frac (-11890775496325949208856126699241761339690555094203547592831095843960494549231308175265952318231332536960979901071331862236966662612548) (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11890775496325949208856126699241761339690555094203547592831095843960494549231308175265952318231332536960979901071331862236966662612548 : Int) * (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) = (-23781550992651898417712253398483522679381110188407095185662191687920989098462616350531904636462665073921959802142663724473933325225096 : Int) * 1 * 79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) = N3.frac (-23781550992651898417712253398483522679381110188407095185662191687920989098462616350531904636462665073921959802142663724473933325225096) (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568292011466325878526884926399700533195544342976813693762273460293605028741740827572034729311642072206530365812661733112315974961028353607230061674329927503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142051078513 : Int) * (67504764276523140186129052309896961367223144500376273400890246736974203673306171329212498806283050796396522075254409887087879928476481 : Int) * (568292011466325878526884926399700533195544342976813693762273460293605028741740827572034729311642072206530365812661733112315974961028353607230061674329927503 : Int) = (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 957460549263 * 593540916023919245170480820426851944813950012149006925367412332852134657719071632048955460495706320842008502881107738314327810267157168798364481 := rfl
  have hBridge32 : ((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) = N3.frac (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753) (568292011466325878526884926399700533195544342976813693762273460293605028741740827572034729311642072206530365812661733112315974961028353607230061674329927503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957460549263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142051078513 : Int) * (-142051078513 : Int) * (916730703395005649843169 : Int) = (20178508906706490291169 : Int) * 957460549263 * 957460549263 := rfl
  have hBridge37 : (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) = N3.frac (20178508906706490291169) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082F04LogY ^ 2) = (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogY) := pow_two q11EdgeS002G035082F04LogY
  have hBridge39 : (q11EdgeS002G035082F04LogY ^ 2) = N3.frac (20178508906706490291169) (916730703395005649843169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 916730703395005649843169 - (20178508906706490291169 : Int) * 1) * (916730703395005649843169 : Int) = (896552194488299159552000 : Int) * 1 * 916730703395005649843169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2)) = N3.frac (896552194488299159552000) (916730703395005649843169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (568292011466325878526884926399700533195544342976813693762273460293605028741740827572034729311642072206530365812661733112315974961028353607230061674329927503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916730703395005649843169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (555783119408368569540113267628145750184928728009315644743706343144567377527727797294563193619819471734801120594501468229389421018908098169904388766695424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (896552194488299159552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 916730703395005649843169 * (555783119408368569540113267628145750184928728009315644743706343144567377527727797294563193619819471734801120594501468229389421018908098169904388766695424000 : Int) = (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 568292011466325878526884926399700533195544342976813693762273460293605028741740827572034729311642072206530365812661733112315974961028353607230061674329927503 * (896552194488299159552000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))) = N3.frac (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753) (555783119408368569540113267628145750184928728009315644743706343144567377527727797294563193619819471734801120594501468229389421018908098169904388766695424000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (555783119408368569540113267628145750184928728009315644743706343144567377527727797294563193619819471734801120594501468229389421018908098169904388766695424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * (277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 : Int) = (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 1 * 555783119408368569540113267628145750184928728009315644743706343144567377527727797294563193619819471734801120594501468229389421018908098169904388766695424000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2)))) = N3.frac (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753) (277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G035082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G035082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815409470751 : Int) * 549755813888 - (407704735375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815409470750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407704735375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815409470750 : Int) = (1 : Int) * 1099511627776 * (407704735375 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) / q11EdgeS002G035082F04LogDown) = N3.frac (1) (815409470750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23781550992651898417712253398483522679381110188407095185662191687920989098462616350531904636462665073921959802142663724473933325225096 : Int) * 277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 - (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165) * (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) = (-913774359996799603153562661528532236279720291808739333611043389599176054025380509741270086321012360904818986485022470040040577349527461378860440469276637083 : Int) * 79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 * 277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) = N3.frac (-913774359996799603153562661528532236279720291808739333611043389599176054025380509741270086321012360904818986485022470040040577349527461378860440469276637083) (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-913774359996799603153562661528532236279720291808739333611043389599176054025380509741270086321012360904818986485022470040040577349527461378860440469276637083 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000) * (11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000 : Int) = (45010105946682088739673442470756714390118389265772030882050393726182988399220877795883272723308976750612673871477916487583546363575331913703287697170195134810138668583581 : Int) * 3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogK : Rat) * L2.lo)) = N3.frac (45010105946682088739673442470756714390118389265772030882050393726182988399220877795883272723308976750612673871477916487583546363575331913703287697170195134810138668583581) (11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23781550992651898417712253398483522679381110188407095185662191687920989098462616350531904636462665073921959802142663724473933325225096 : Int) * 277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 + (9589124570245946229241123443223457266115542724213694170912213963329864666052467945773394238392232426380089534792101873320203896650729427004952753 : Int) * 79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165) * (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) = (-913774359785838862608151844485227520528804231954197393678342117839107346832123487088115791513997687660189873104660500274614336136482975652544393075167676517 : Int) * 79555324009643958969017194892898378132157009402830161533761098668492619139897290200680943956229667673652304816691655581604713789960165 * 277891559704184284770056633814072875092464364004657822371853171572283688763863898647281596809909735867400560297250734114694710509454049084952194383347712000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) = N3.frac (-913774359785838862608151844485227520528804231954197393678342117839107346832123487088115791513997687660189873104660500274614336136482975652544393075167676517) (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815409470750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-913774359785838862608151844485227520528804231954197393678342117839107346832123487088115791513997687660189873104660500274614336136482975652544393075167676517 : Int) * 815409470750 + (1 : Int) * 3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000) * (436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000 : Int) = (-130539194254584294635041544776778039356925354791073270632466135638591326977794168772538479914567003389866277925974596124030284136699976798150870264705499443 : Int) * 3056807156746027132470622971954801626017108004051236046090384887295120576402502885120097564909007094541406163269758075261641815603994539934474138216824832000 * 815409470750 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) / q11EdgeS002G035082F04LogDown)) = N3.frac (-130539194254584294635041544776778039356925354791073270632466135638591326977794168772538479914567003389866277925974596124030284136699976798150870264705499443) (436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-130539194254584294635041544776778039356925354791073270632466135638591326977794168772538479914567003389866277925974596124030284136699976798150870264705499443 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000) * (1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000 : Int) = (6430015135357305805369550211271891054785189809412001752844729560366961611275112384567967057994606429944220627788740582853141895460585447817780004009217257712923233013957 : Int) * 436686736678003876067231853136400232288158286293033720870054983899302939486071840731442509272715299220200880467108296465948830800570648562067734030974976000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) / q11EdgeS002G035082F04LogDown)) + ((q11EdgeS002G035082F04LogK : Rat) * L2.hi)) = N3.frac (6430015135357305805369550211271891054785189809412001752844729560366961611275112384567967057994606429944220627788740582853141895460585447817780004009217257712923233013957) (1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244062219957 : Int) * 11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000 ≤ (45010105946682088739673442470756714390118389265772030882050393726182988399220877795883272723308976750612673871477916487583546363575331913703287697170195134810138668583581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2238771148399690162431335948499598266110954505816996525553286347028823628066814003246711430056441838477766878892593626158433468470173043902224980955328202614537617145856 rfl
  have hInt115 : (45010105946682088739673442470756714390118389265772030882050393726182988399220877795883272723308976750612673871477916487583546363575331913703287697170195134810138668583581 : Int) * 1099511627776 < ((4244062219957 : Int)+1) * 11660793902382000474817745101756292823856765762524551567422427701168520265207301655273809680591610315480827954367668438955847990432718429315468361728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9422022753982310312386409153256694557745811256707555041869141354139696637140487652027098250535168477003061075475074812797414521962545385413243380772671797385462382854143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogK : Rat) * L2.lo))) = N3.frac (4244062219957) 1099511627776 := root129_rdn_cert (4244062219957 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244062220035 : Int)-1) * 1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000 < (6430015135357305805369550211271891054785189809412001752844729560366961611275112384567967057994606429944220627788740582853141895460585447817780004009217257712923233013957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702103738968595720844300610979324202135657605853417429707209574342699726792694278734064582935016175381383168221692521924535347174890355434753070031114842504403596869631 rfl
  have hInt119 : (6430015135357305805369550211271891054785189809412001752844729560366961611275112384567967057994606429944220627788740582853141895460585447817780004009217257712923233013957 : Int) * 1099511627776 ≤ (4244062220035 : Int) * 1665827700340285782116820728822327546265252251789221652488918243024074323601043093610544240084515759354403993481095491279406855776102632759352623104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963723961371690061272520117843003344129594645935804222781708668681374596808348814876479657149499583973020825259402969354871508601212277324599553072885157495596403130368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) / q11EdgeS002G035082F04LogDown)) + ((q11EdgeS002G035082F04LogK : Rat) * L2.hi))) = N3.frac (4244062220035) 1099511627776 := root129_rup_cert (4244062220035 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082F04LogPositive.lo = N3.frac (4244062219957) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082F04LogPositive.hi = N3.frac (4244062220035) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244062219957 : Int) * 1099511627776 = (4244062219957 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogK : Rat) * L2.lo))) = q11EdgeS002G035082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244062220035 : Int) * 1099511627776 = (4244062220035 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082F04LogY * q11EdgeS002G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F04LogY) * q11EdgeS002G035082F04LogP6) / ((1 : Rat) - (q11EdgeS002G035082F04LogY ^ 2))))) + ((q11EdgeS002G035082F04LogUp - q11EdgeS002G035082F04LogDown) / q11EdgeS002G035082F04LogDown)) + ((q11EdgeS002G035082F04LogK : Rat) * L2.hi))) = q11EdgeS002G035082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082F04LogValue : QI := ⟨((4244062219957 : Rat) / 1099511627776), ((4244062220035 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F04LogValue_exact : logI q11EdgeS002G035082F04LogArgument = q11EdgeS002G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082F04LogArgument q11EdgeS002G035082F04LogK q11EdgeS002G035082F04LogPositive q11EdgeS002G035082F04LogValue q11EdgeS002G035082F04LogK_exact q11EdgeS002G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04LogArgument = N3.frac (1205372529831810907012350396229170319858620601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (1205372529831810907012350396229170319858620601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205372529831810907012350396229170319858620600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F04LogPositive.lo = N3.frac (4244062219957) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082F04LogPositive.hi = N3.frac (4244062220035) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082F04LogValue.lo = N3.frac (4244062219957) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082F04LogValue.hi = N3.frac (4244062220035) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244062219957 : Int) * 1099511627776 = (4244062219957 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082F04LogPositive.lo = q11EdgeS002G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4244062220035 : Int) * 1099511627776 = (4244062220035 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082F04LogPositive.hi = q11EdgeS002G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082F04AtanMagnitude : Rat := ((34703577143228637265301 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082F04AtanReduced : Rat := ((1016987362650000000000 : Rat) / 34703577143228637265301)
def q11EdgeS002G035082F04AtanRatio : Rat := ((1016987362650000000000 : Rat) / 34703577143228637265301)
def q11EdgeS002G035082F04AtanDown : Rat := ((32221157661 : Rat) / 1099511627776)
def q11EdgeS002G035082F04AtanUp : Rat := ((16110578831 : Rat) / 549755813888)
def q11EdgeS002G035082F04AtanIndex : Nat := 0
theorem q11EdgeS002G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082F04AtanArgument = q11EdgeS002G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082F04AtanArgument = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (34703577143228637265301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34703577143228637265301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082F04AtanMagnitude = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34703577143228637265301 : Int) * 1016987362650000000000 = (34703577143228637265301 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082F04AtanArgument = q11EdgeS002G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082F04AtanMagnitude = q11EdgeS002G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G035082F04AtanMagnitude = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (34703577143228637265301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33686589780578637265300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (34703577143228637265301 : Int) = (1016987362650000000000 : Int) * 1 * (34703577143228637265301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082F04AtanMagnitude) = N3.frac (1016987362650000000000) (34703577143228637265301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082F04AtanReduced = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hInt14 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 34703577143228637265301 = (1016987362650000000000 : Int) * 34703577143228637265301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082F04AtanMagnitude) = q11EdgeS002G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082F04AtanIndex_exact : atIdx q11EdgeS002G035082F04AtanReduced = q11EdgeS002G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G035082F04AtanReduced = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34703577143228637265301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34703577143228637265300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 34703577143228637265301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26567678242028637265300 rfl
  have hBridge13 : q11EdgeS002G035082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082F04AtanIndex]
theorem q11EdgeS002G035082F04AtanRatio_exact : (q11EdgeS002G035082F04AtanReduced - (q11EdgeS002G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082F04AtanReduced * ((q11EdgeS002G035082F04AtanIndex : Rat) / 4)) = q11EdgeS002G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G035082F04AtanReduced = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 34703577143228637265301) * (34703577143228637265301 : Int) = (1016987362650000000000 : Int) * 34703577143228637265301 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082F04AtanReduced - ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (34703577143228637265301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34703577143228637265301 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082F04AtanReduced * ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082F04AtanReduced * ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (34703577143228637265301 : Int) = (1016987362650000000000 : Int) * 34703577143228637265301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F04AtanReduced - ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F04AtanReduced * ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (34703577143228637265301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082F04AtanRatio = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hInt35 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34703577143228637265301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 34703577143228637265301 = (1016987362650000000000 : Int) * 34703577143228637265301 := rfl
  have hBridge38 : ((q11EdgeS002G035082F04AtanReduced - ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F04AtanReduced * ((q11EdgeS002G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082F04AtanDown_exact : rdn q11EdgeS002G035082F04AtanRatio = q11EdgeS002G035082F04AtanDown := by
  have hBridge1 : q11EdgeS002G035082F04AtanRatio = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hInt2 : 0 < (34703577143228637265301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32221157661 : Int) * 34703577143228637265301 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2276825070956594379039 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((32221157661 : Int)+1) * 34703577143228637265301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32426752072272042886261 rfl
  have hBridge5 : (rdn q11EdgeS002G035082F04AtanRatio) = N3.frac (32221157661) 1099511627776 := root129_rdn_cert (32221157661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32221157661 : Int) * 1099511627776 = (32221157661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082F04AtanRatio) = q11EdgeS002G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082F04AtanUp_exact : rup q11EdgeS002G035082F04AtanRatio = q11EdgeS002G035082F04AtanUp := by
  have hBridge1 : q11EdgeS002G035082F04AtanRatio = N3.frac (1016987362650000000000) (34703577143228637265301) := rfl
  have hInt2 : 0 < (34703577143228637265301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32221157662 : Int)-1) * 34703577143228637265301 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2276825070956594379038 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (32221157662 : Int) * 34703577143228637265301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32426752072272042886262 rfl
  have hBridge5 : (rup q11EdgeS002G035082F04AtanRatio) = N3.frac (32221157662) 1099511627776 := root129_rup_cert (32221157662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F04AtanUp = N3.frac (16110578831) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32221157662 : Int) * 549755813888 = (16110578831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082F04AtanRatio) = q11EdgeS002G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082F04AtanH0 : Rat := ((12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961 : Rat) / (5 * 2 ^ 400))
def q11EdgeS002G035082F04AtanH1 : Rat := ((10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117 : Rat) / (15 * 2 ^ 320))
def q11EdgeS002G035082F04AtanH2 : Rat := ((1765763977201712523479486349450601845787509893263266141066937889033601001 : Rat) / (5 * 2 ^ 240))
def q11EdgeS002G035082F04AtanH3 : Rat := ((1460526126256682739742417091567980632129525438085 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G035082F04AtanH4 : Rat := ((1208076380795616886440877 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F04AtanP1 : Rat := ((1038203001015018990921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082F04AtanP2 : Rat := ((1077865471316591523892573477930285080428241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082F04AtanP3 : Rat := ((1119043167011353192924196260414237354930486516845134506370999961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082F04AtanP4 : Rat := ((1161793974256537985130383123383491590091516830711495728345635767595292826071950354081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082F04AtanP5 : Rat := ((1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082F04AtanP6 : Rat := ((1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082F04AtanH6_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 6 0 = q11EdgeS002G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082F04AtanH5_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 5 1 = q11EdgeS002G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1038203001015018990921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH6)) = q11EdgeS002G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 5 0 q11EdgeS002G035082F04AtanH6 q11EdgeS002G035082F04AtanH5 q11EdgeS002G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5f073e28b28a89e : q11EdgeS002G035082F04AtanH4 = N3.frac (1208076380795616886440877) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanH4_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 4 2 = q11EdgeS002G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH4 = N3.frac (1208076380795616886440877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5f073e28b28a89e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1038203001015018990921 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-94382091001365362811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH5) = N3.frac (-94382091001365362811) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-94382091001365362811 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208076380795616886440877 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH5)) = N3.frac (1208076380795616886440877) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208076380795616886440877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208076380795616886440877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH5)) = q11EdgeS002G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 4 1 q11EdgeS002G035082F04AtanH5 q11EdgeS002G035082F04AtanH4 q11EdgeS002G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cf1d7dd1777a52d : q11EdgeS002G035082F04AtanH3 = N3.frac (1460526126256682739742417091567980632129525438085) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanH3_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 3 3 = q11EdgeS002G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH3 = N3.frac (1460526126256682739742417091567980632129525438085) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cf1d7dd1777a52d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH4 = N3.frac (1208076380795616886440877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5f073e28b28a89e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1038203001015018990921 : Int) * (1208076380795616886440877 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-139358724888596923038248735471769646629586413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH4) = N3.frac (-139358724888596923038248735471769646629586413) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-139358724888596923038248735471769646629586413 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460526126256682739742417091567980632129525438085 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH4)) = N3.frac (1460526126256682739742417091567980632129525438085) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460526126256682739742417091567980632129525438085 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460526126256682739742417091567980632129525438085 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH4)) = q11EdgeS002G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 3 2 q11EdgeS002G035082F04AtanH4 q11EdgeS002G035082F04AtanH3 q11EdgeS002G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4bcb7b5789f8cade : q11EdgeS002G035082F04AtanH2 = N3.frac (1765763977201712523479486349450601845787509893263266141066937889033601001) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanH2_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 2 4 = q11EdgeS002G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH2 = N3.frac (1765763977201712523479486349450601845787509893263266141066937889033601001) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bcb7b5789f8cade
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH3 = N3.frac (1460526126256682739742417091567980632129525438085) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cf1d7dd1777a52d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1038203001015018990921 : Int) * (1460526126256682739742417091567980632129525438085 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-216617515334361220762230258463334007994800722470563410933662451803755 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH3) = N3.frac (-216617515334361220762230258463334007994800722470563410933662451803755) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-216617515334361220762230258463334007994800722470563410933662451803755 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1765763977201712523479486349450601845787509893263266141066937889033601001 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH3)) = N3.frac (1765763977201712523479486349450601845787509893263266141066937889033601001) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1765763977201712523479486349450601845787509893263266141066937889033601001 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1765763977201712523479486349450601845787509893263266141066937889033601001 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH3)) = q11EdgeS002G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 2 3 q11EdgeS002G035082F04AtanH3 q11EdgeS002G035082F04AtanH2 q11EdgeS002G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3826be0c34ab8d55 : q11EdgeS002G035082F04AtanH1 = N3.frac (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanH1_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 1 5 = q11EdgeS002G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH1 = N3.frac (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3826be0c34ab8d55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH2 = N3.frac (1765763977201712523479486349450601845787509893263266141066937889033601001) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bcb7b5789f8cade
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1038203001015018990921 : Int) * (1765763977201712523479486349450601845787509893263266141066937889033601001 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-1833221460215033517357907061313939942364874001962981043899502931510780594483470559897955511921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH2) = N3.frac (-1833221460215033517357907061313939942364874001962981043899502931510780594483470559897955511921) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-1833221460215033517357907061313939942364874001962981043899502931510780594483470559897955511921 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH2)) = N3.frac (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH2)) = q11EdgeS002G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 1 4 q11EdgeS002G035082F04AtanH2 q11EdgeS002G035082F04AtanH1 q11EdgeS002G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_394f8dc0620ba2f1 : q11EdgeS002G035082F04AtanH0 = N3.frac (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanH0_exact : hsum (-q11EdgeS002G035082F04AtanDown ^ 2) 0 6 = q11EdgeS002G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge8 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (-1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F04AtanH0 = N3.frac (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_394f8dc0620ba2f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F04AtanH1 = N3.frac (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3826be0c34ab8d55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1038203001015018990921 : Int) * (10674435515223905311423034809663818753186427989777374906603509530316566287119752338435116568147117 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-3694076995348919643783060703691622222691611902791188150578914995346750310628572002487417301481961137994231742671774919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH1) = N3.frac (-3694076995348919643783060703691622222691611902791188150578914995346750310628572002487417301481961137994231742671774919) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-3694076995348919643783060703691622222691611902791188150578914995346750310628572002487417301481961137994231742671774919 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH1)) = N3.frac (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F04AtanDown ^ 2)) * q11EdgeS002G035082F04AtanH1)) = q11EdgeS002G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F04AtanDown ^ 2) 0 5 q11EdgeS002G035082F04AtanH1 q11EdgeS002G035082F04AtanH0 q11EdgeS002G035082F04AtanH1_exact hBridge33
theorem q11EdgeS002G035082F04AtanP0_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98652faafdd362ca : q11EdgeS002G035082F04AtanP1 = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP1_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP1 = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98652faafdd362ca
  have hBridge2 : q11EdgeS002G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP0 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1038203001015018990921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1038203001015018990921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP0 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 0 q11EdgeS002G035082F04AtanP0 q11EdgeS002G035082F04AtanP1 q11EdgeS002G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5a803dc11faa0fb : q11EdgeS002G035082F04AtanP2 = N3.frac (1077865471316591523892573477930285080428241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP2_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP2 = N3.frac (1077865471316591523892573477930285080428241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5a803dc11faa0fb
  have hBridge2 : q11EdgeS002G035082F04AtanP1 = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98652faafdd362ca
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1038203001015018990921 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1077865471316591523892573477930285080428241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP1 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1077865471316591523892573477930285080428241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1077865471316591523892573477930285080428241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1077865471316591523892573477930285080428241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP1 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 1 q11EdgeS002G035082F04AtanP1 q11EdgeS002G035082F04AtanP2 q11EdgeS002G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1cb7037f0d45e45 : q11EdgeS002G035082F04AtanP3 = N3.frac (1119043167011353192924196260414237354930486516845134506370999961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP3_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP3 = N3.frac (1119043167011353192924196260414237354930486516845134506370999961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1cb7037f0d45e45
  have hBridge2 : q11EdgeS002G035082F04AtanP2 = N3.frac (1077865471316591523892573477930285080428241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5a803dc11faa0fb
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1077865471316591523892573477930285080428241 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1119043167011353192924196260414237354930486516845134506370999961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP2 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1119043167011353192924196260414237354930486516845134506370999961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119043167011353192924196260414237354930486516845134506370999961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1119043167011353192924196260414237354930486516845134506370999961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP2 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 2 q11EdgeS002G035082F04AtanP2 q11EdgeS002G035082F04AtanP3 q11EdgeS002G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4b957475792e4f3 : q11EdgeS002G035082F04AtanP4 = N3.frac (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP4_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP4 = N3.frac (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4b957475792e4f3
  have hBridge2 : q11EdgeS002G035082F04AtanP3 = N3.frac (1119043167011353192924196260414237354930486516845134506370999961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1cb7037f0d45e45
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119043167011353192924196260414237354930486516845134506370999961 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP3 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP3 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 3 q11EdgeS002G035082F04AtanP3 q11EdgeS002G035082F04AtanP4 q11EdgeS002G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b86f5f84dca0969d : q11EdgeS002G035082F04AtanP5 = N3.frac (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP5_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP5 = N3.frac (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86f5f84dca0969d
  have hBridge2 : q11EdgeS002G035082F04AtanP4 = N3.frac (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4b957475792e4f3
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1161793974256537985130383123383491590091516830711495728345635767595292826071950354081 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP4 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP4 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 4 q11EdgeS002G035082F04AtanP4 q11EdgeS002G035082F04AtanP5 q11EdgeS002G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e1adaa6bbc454194 : q11EdgeS002G035082F04AtanP6 = N3.frac (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanP6_exact : (q11EdgeS002G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G035082F04AtanP6 = N3.frac (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e1adaa6bbc454194
  have hBridge2 : q11EdgeS002G035082F04AtanP5 = N3.frac (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86f5f84dca0969d
  have hBridge3 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32221157661 : Int) * (32221157661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1038203001015018990921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F04AtanDown ^ 2) = (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanDown) := pow_two q11EdgeS002G035082F04AtanDown
  have hBridge10 : (q11EdgeS002G035082F04AtanDown ^ 2) = N3.frac (1038203001015018990921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1206177990634303453184288586700059099822622921279548175206694467484724951445156468487017851541705274298601 : Int) * (1038203001015018990921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F04AtanP5 * (q11EdgeS002G035082F04AtanDown ^ 2)) = N3.frac (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F04AtanP5 * (q11EdgeS002G035082F04AtanDown ^ 2)) = q11EdgeS002G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F04AtanDown ^ 2) 5 q11EdgeS002G035082F04AtanP5 q11EdgeS002G035082F04AtanP6 q11EdgeS002G035082F04AtanP5_exact hBridge19
def q11EdgeS002G035082F04AtanSeries : QI := ⟨((6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Rat) / (65 * 2 ^ 520)), ((6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS002G035082F04AtanShifted : QI := ⟨((6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Rat) / (65 * 2 ^ 520)), ((6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS002G035082F04AtanPositive : QI := ⟨((6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Rat) / (1239776611328125 * 2 ^ 520)), ((6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Rat) / (1239776611328125 * 2 ^ 520))⟩
def q11EdgeS002G035082F04AtanValue : QI := ⟨((847448443705 : Rat) / 549755813888), ((423724221853 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e7284b0ff3e54605 : q11EdgeS002G035082F04AtanSeries.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a69f041ba07234c : q11EdgeS002G035082F04AtanSeries.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanSeries_exact : atser q11EdgeS002G035082F04AtanRatio = q11EdgeS002G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082F04AtanRatio q11EdgeS002G035082F04AtanDown q11EdgeS002G035082F04AtanUp q11EdgeS002G035082F04AtanH0 q11EdgeS002G035082F04AtanP6 q11EdgeS002G035082F04AtanSeries
    q11EdgeS002G035082F04AtanDown_exact q11EdgeS002G035082F04AtanUp_exact q11EdgeS002G035082F04AtanH0_exact q11EdgeS002G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04AtanDown = N3.frac (32221157661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082F04AtanUp = N3.frac (16110578831) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082F04AtanH0 = N3.frac (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_394f8dc0620ba2f1
  have hBridge7 : q11EdgeS002G035082F04AtanP6 = N3.frac (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e1adaa6bbc454194
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32221157661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32221157661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (32221157661 : Int) * (12907555313439194028635812799311367749425837352243326376002717867707891359773577401145739349099207196041521628121065691961 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (415896374772402542933444272957493332483800647553575011196263339379917708197124110704303509605737073393759603482030268856013441263221 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) = N3.frac (415896374772402542933444272957493332483800647553575011196263339379917708197124110704303509605737073393759603482030268856013441263221) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32221157661 : Int) * (1252257609634799314931038043356583823136697793534213081788768023179149827755514746249720833840801836153005525669149503062001521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) = N3.frac (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat)) = N3.frac (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((415896374772402542933444272957493332483800647553575011196263339379917708197124110704303509605737073393759603482030268856013441263221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) - ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat))) = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((415896374772402542933444272957493332483800647553575011196263339379917708197124110704303509605737073393759603482030268856013441263221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40349189872229861358487768137381441007649679160376706105884582373810689048051434401122663464420860137344280761589848661940553266362802381 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (6536242254704236469442683358678573507951686758096310858592938518246044287071177929233676133450506157786361730641100059948134363612314944538967206522168599553 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) + ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat))) = N3.frac (6536242254704236469442683358678573507951686758096310858592938518246044287071177929233676133450506157786361730641100059948134363612314944538967206522168599553) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16110578831 : Int) * 1099511627776 - (32221157661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G035082F04AtanUp - q11EdgeS002G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((6536242254704236469442683358678573507951686758096310858592938518246044287071177929233676133450506157786361730641100059948134363612314944538967206522168599553 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) + ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F04AtanUp - q11EdgeS002G035082F04AtanDown)) = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082F04AtanSeries.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7284b0ff3e54605
  have hBridge52 : q11EdgeS002G035082F04AtanSeries.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a69f041ba07234c
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) - ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat))) = q11EdgeS002G035082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanH0) + ((q11EdgeS002G035082F04AtanDown * q11EdgeS002G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F04AtanUp - q11EdgeS002G035082F04AtanDown)) = q11EdgeS002G035082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b3c830ef68acd7f : q11EdgeS002G035082F04AtanShifted.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_369ca19ddcaf67f8 : q11EdgeS002G035082F04AtanShifted.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanShifted_exact : atanS q11EdgeS002G035082F04AtanReduced = q11EdgeS002G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082F04AtanReduced q11EdgeS002G035082F04AtanRatio q11EdgeS002G035082F04AtanIndex q11EdgeS002G035082F04AtanSeries q11EdgeS002G035082F04AtanShifted
    q11EdgeS002G035082F04AtanIndex_exact q11EdgeS002G035082F04AtanRatio_exact q11EdgeS002G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04AtanSeries.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7284b0ff3e54605
  have hBridge5 : q11EdgeS002G035082F04AtanSeries.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a69f041ba07234c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082F04AtanSeries.lo) = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082F04AtanSeries.hi) = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082F04AtanShifted.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b3c830ef68acd7f
  have hBridge17 : q11EdgeS002G035082F04AtanShifted.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_369ca19ddcaf67f8
  have hInt18 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082F04AtanSeries.lo) = q11EdgeS002G035082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082F04AtanSeries.hi) = q11EdgeS002G035082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_30e99093fde47d60 : q11EdgeS002G035082F04AtanPositive.lo = N3.frac (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b663337afff5eb1 : q11EdgeS002G035082F04AtanPositive.hi = N3.frac (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F04AtanPositive_exact : atanP q11EdgeS002G035082F04AtanMagnitude = q11EdgeS002G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082F04AtanMagnitude q11EdgeS002G035082F04AtanReduced q11EdgeS002G035082F04AtanShifted q11EdgeS002G035082F04AtanPositive
    q11EdgeS002G035082F04AtanReduced_exact q11EdgeS002G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04AtanMagnitude = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (34703577143228637265301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33686589780578637265300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082F04AtanShifted.lo = N3.frac (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b3c830ef68acd7f
  have hBridge24 : q11EdgeS002G035082F04AtanShifted.hi = N3.frac (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_369ca19ddcaf67f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (6536242254907150125213222853718377327888242567969969737866161643051889489446827092256960898758326054485488708766488810471025794100519062958120945067077460993 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Int) * 100000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F04AtanShifted.hi) = N3.frac (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (6536242254704236469039191459956274894366809076722496448516441726642277226012332105495569242969991813775135095996891458574691555996416457919561673858540575743 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Int) * 200000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F04AtanShifted.lo) = N3.frac (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082F04AtanPositive.lo = N3.frac (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30e99093fde47d60
  have hBridge46 : q11EdgeS002G035082F04AtanPositive.hi = N3.frac (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b663337afff5eb1
  have hInt47 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F04AtanShifted.hi) = q11EdgeS002G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F04AtanShifted.lo) = q11EdgeS002G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082F04AtanValue_exact : atanI q11EdgeS002G035082F04AtanArgument = q11EdgeS002G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082F04AtanArgument q11EdgeS002G035082F04AtanMagnitude q11EdgeS002G035082F04AtanPositive q11EdgeS002G035082F04AtanValue
    q11EdgeS002G035082F04AtanMagnitude_exact q11EdgeS002G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04AtanArgument = N3.frac (34703577143228637265301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (34703577143228637265301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34703577143228637265301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F04AtanPositive.lo = N3.frac (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30e99093fde47d60
  have hBridge10 : q11EdgeS002G035082F04AtanPositive.hi = N3.frac (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b663337afff5eb1
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1694896887410 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) ≤ (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2738207344093061622788826113067915717958760020921039813116801552173262247320420702249901952878592521618242118078497782115008960226179424171118158537956391803914500360372224 rfl
  have hInt13 : (6559709998676340927511014073626449305202869930608940652825165411193531213473506504348467046545396142576101854106910543664340070776433812759476881402388534332149869798562499 : Int) * 1099511627776 < ((1694896887410 : Int)+1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1517200446171922808228320492807963179922874638934944413211477226351711688005656219098349167145082882677910571287330310196973473283471586798208927328232408196085499639627775 rfl
  have hBridge14 : (rdn q11EdgeS002G035082F04AtanPositive.lo) = N3.frac (1694896887410) 1099511627776 := root129_rdn_cert (1694896887410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1694896887412 : Int)-1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) < (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2738207375949251778306107124450249950410442064250918823341001040633997594342159537591555054255923682332188143133269826182285044975457924025616890812691870744413352407072767 rfl
  have hInt17 : (6559709998680211198379116357362360226532482517032780215949936589490247891949098074227599172840303776341899842128324036192876769856046892678711950567780281613597152200549693 : Int) * 1099511627776 ≤ (1694896887412 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1517200414315732652711039481425628947471192595605065402987277737890976340983917383756696065767751721963964546232558266129697388534193086943710195053496929255586647592927232 rfl
  have hBridge18 : (rup q11EdgeS002G035082F04AtanPositive.hi) = N3.frac (1694896887412) 1099511627776 := root129_rup_cert (1694896887412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082F04AtanValue.lo = N3.frac (847448443705) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G035082F04AtanValue.hi = N3.frac (423724221853) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694896887410 : Int) * 549755813888 = (847448443705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082F04AtanPositive.lo) = q11EdgeS002G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694896887412 : Int) * 274877906944 = (423724221853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082F04AtanPositive.hi) = q11EdgeS002G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082F04 : EV := ⟨⟨((3691753126081 : Rat) / 549755813888), ((461469140777 : Rat) / 68719476736)⟩, ⟨((4244062219957 : Rat) / 2199023255552), ((4244062220035 : Rat) / 2199023255552)⟩, ⟨((847448443705 : Rat) / 549755813888), ((423724221853 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G035082F04AtU_exact : edge q11EdgeS002G035082F04U q11EdgeS002G035082Y = q11EdgeS002G035082F04 := by
  refine q11Edge082_exact q11EdgeS002G035082F04U q11EdgeS002G035082Y q11EdgeS002G035082F04LogArgument q11EdgeS002G035082F04AtanArgument q11EdgeS002G035082F04LogValue q11EdgeS002G035082F04AtanValue q11EdgeS002G035082F04
    q11EdgeS002G035082F04LogArgument_exact q11EdgeS002G035082F04AtanArgument_exact q11EdgeS002G035082F04LogValue_exact q11EdgeS002G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F04U = N3.frac (34703577143228637265301) (5039444834987502245000) := rfl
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
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (34703577143228637265301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34703577143228637265301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082F04LogValue.lo = N3.frac (4244062219957) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082F04LogValue.hi = N3.frac (4244062220035) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244062219957 : Int) * (2199023255552 : Int) = (4244062219957 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) = N3.frac (4244062219957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4244062220035 : Int) * (2199023255552 : Int) = (4244062220035 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) = N3.frac (4244062220035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082F04AtanValue.lo = N3.frac (847448443705) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G035082F04AtanValue.hi = N3.frac (423724221853) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244062219957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045038964405 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045038964405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34703577143228637265301 : Int) * (2045038964405 : Int) * (2216371277441785724006561742848000 : Int) = (14194033492427464142234109656122181 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (14194033492427464142234109656122181) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (847448443705 : Int) * (4328850151253487742200315904 : Int) = (1346631808977179600966015625 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.lo) = N3.frac (1346631808977179600966015625) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14194033492427464142234109656122181 : Int) * 4328850151253487742200315904 + (1346631808977179600966015625 : Int) * 2216371277441785724006561742848000) * (2216371277441785724006561742848000 : Int) = (14883508978623780097928709656122181 : Int) * 2216371277441785724006561742848000 * 4328850151253487742200315904 := rfl
  have hBridge57 : ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.lo)) = N3.frac (14883508978623780097928709656122181) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4244062220035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045038964483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (2045038964483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34703577143228637265301 : Int) * (2045038964483 : Int) * (11081856387208928620032808714240000 : Int) = (70970167464844199728342381987304383 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (70970167464844199728342381987304383) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (423724221853 : Int) * (2164425075626743871100157952 : Int) = (673315904489384321860078125 : Int) * 1007888966997500449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.hi) = N3.frac (673315904489384321860078125) (2164425075626743871100157952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70970167464844199728342381987304383 : Int) * 2164425075626743871100157952 + (673315904489384321860078125 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (74417544895829847456265981987304383 : Int) * 11081856387208928620032808714240000 * 2164425075626743871100157952 := rfl
  have hBridge77 : ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.hi)) = N3.frac (74417544895829847456265981987304383) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216371277441785724006561742848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7383506252162 : Int) * 2216371277441785724006561742848000 ≤ (14883508978623780097928709656122181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1640037583503835374901147211923456 rfl
  have hInt80 : (14883508978623780097928709656122181 : Int) * 1099511627776 < ((7383506252162 : Int)+1) * 2216371277441785724006561742848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576333693937950349105414530924543 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.lo))) = N3.frac (7383506252162) 1099511627776 := root129_rdn_cert (7383506252162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7383506252432 : Int)-1) * 11081856387208928620032808714240000 < (74417544895829847456265981987304383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7898531843759003730875534391902207 rfl
  have hInt84 : (74417544895829847456265981987304383 : Int) * 1099511627776 ≤ (7383506252432 : Int) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3183324543449924889157274322337792 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.hi))) = N3.frac (7383506252432) 1099511627776 := root129_rup_cert (7383506252432 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082F04.g.lo = N3.frac (3691753126081) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7383506252162 : Int) * 549755813888 = (3691753126081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.lo))) = q11EdgeS002G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082F04.g.hi = N3.frac (461469140777) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7383506252432 : Int) * 68719476736 = (461469140777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F04AtanValue.hi))) = q11EdgeS002G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082F04.l.lo = N3.frac (4244062219957) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244062219957 : Int) * 2199023255552 = (4244062219957 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.lo) = q11EdgeS002G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082F04.l.hi = N3.frac (4244062220035) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4244062220035 : Int) * 2199023255552 = (4244062220035 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F04LogValue.hi) = q11EdgeS002G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082F04.a.lo = N3.frac (847448443705) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847448443705 : Int) * 549755813888 = (847448443705 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G035082F04AtanValue.lo = q11EdgeS002G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082F04.a.hi = N3.frac (423724221853) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423724221853 : Int) * 274877906944 = (423724221853 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G035082F04AtanValue.hi = q11EdgeS002G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082F04_exact : edge (q11EdgeS002G035082X + frequencyEdge 4) q11EdgeS002G035082Y = q11EdgeS002G035082F04 := by
  rw [q11EdgeS002G035082F04U_exact]
  exact q11EdgeS002G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
