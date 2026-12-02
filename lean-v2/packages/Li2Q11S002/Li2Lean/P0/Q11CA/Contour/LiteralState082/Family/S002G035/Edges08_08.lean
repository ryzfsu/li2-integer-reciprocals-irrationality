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
def q11EdgeS002G035082P08U : Rat := ((5726769342050499356551 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082P08LogArgument : Rat := ((33830150392839311912799037503896065026615601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082P08AtanArgument : Rat := ((818109906007214193793 : Rat) / 145283908950000000000)
theorem q11EdgeS002G035082P08U_exact : q11EdgeS002G035082X - pinnedEdge 8 = q11EdgeS002G035082P08U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (40 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (5726769342050499356551 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 8) = N3.frac (5726769342050499356551) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P08U = N3.frac (5726769342050499356551) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5726769342050499356551 : Int) * 5039444834987502245000 = (5726769342050499356551 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 8) = q11EdgeS002G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P08LogArgument_exact : q11EdgeS002G035082P08U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P08LogArgument := by
  have hBridge1 : q11EdgeS002G035082P08U = N3.frac (5726769342050499356551) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5726769342050499356551 : Int) * (5726769342050499356551 : Int) * (25396004244882213731232465343880040025000000 : Int) = (32795887097049509297776537503896065026615601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082P08U * q11EdgeS002G035082P08U) = N3.frac (32795887097049509297776537503896065026615601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08U ^ 2) = (q11EdgeS002G035082P08U * q11EdgeS002G035082P08U) := pow_two q11EdgeS002G035082P08U
  have hBridge8 : (q11EdgeS002G035082P08U ^ 2) = N3.frac (32795887097049509297776537503896065026615601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32795887097049509297776537503896065026615601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P08U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P08LogArgument = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 = (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P08U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P08AtanArgument_exact : q11EdgeS002G035082P08U / q11EdgeS002G035082Y = q11EdgeS002G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P08U = N3.frac (5726769342050499356551) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5726769342050499356551 : Int) * 1007888966997500449 * (145283908950000000000 : Int) = (818109906007214193793 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P08U / q11EdgeS002G035082Y) = N3.frac (818109906007214193793) (145283908950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P08AtanArgument = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hInt10 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (818109906007214193793 : Int) * 145283908950000000000 = (818109906007214193793 : Int) * 145283908950000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P08U / q11EdgeS002G035082Y) = q11EdgeS002G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P08LogK : Int := 0
def q11EdgeS002G035082P08LogDown : Rat := ((91541575221 : Rat) / 68719476736)
def q11EdgeS002G035082P08LogUp : Rat := ((1464665203537 : Rat) / 1099511627776)
def q11EdgeS002G035082P08LogY : Rat := ((22822098485 : Rat) / 160261051957)
theorem q11EdgeS002G035082P08LogK_exact : logRed q11EdgeS002G035082P08LogArgument = q11EdgeS002G035082P08LogK := by
  have hBridge1 : q11EdgeS002G035082P08LogArgument = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9410057032912941908214394507009272370744401 : Int) * 33830150392839311912799037503896065026615601 + (-12535186305648554768901711668984532939793682 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P08LogArgument.num = (33830150392839311912799037503896065026615601 : Int) ∧ q11EdgeS002G035082P08LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (9410057032912941908214394507009272370744401) (-12535186305648554768901711668984532939793682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33830150392839311912799037503896065026615601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33830150392839311912799037503896065026615601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33830150392839311912799037503896065026615601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33830150392839311912799037503896065026615601 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P08LogArgument / pow2z (0 : Int)) = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33830150392839311912799037503896065026615601 : Int) * 3 ≤ (4 : Int) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93565801010919186532748863831965020153197 rfl
  have hBridge42 : (q11EdgeS002G035082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt45 : (2 : Int) * 25396004244882213731232465343880040025000000 ≤ (33830150392839311912799037503896065026615601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50698442688753508275932181823928115029846803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33830150392839311912799037503896065026615601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G035082P08LogDown_exact : rdn (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK) = q11EdgeS002G035082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogArgument = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33830150392839311912799037503896065026615601 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK) = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25396004244882213731232465343880040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464665203536 : Int) * 25396004244882213731232465343880040025000000 ≤ (33830150392839311912799037503896065026615601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6110134643605041249709344150812691346533376 rfl
  have hInt18 : (33830150392839311912799037503896065026615601 : Int) * 1099511627776 < ((1464665203536 : Int)+1) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19285869601277172481523121193067348678466623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK)) = N3.frac (1464665203536) 1099511627776 := root129_rdn_cert (1464665203536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P08LogDown = N3.frac (91541575221) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464665203536 : Int) * 68719476736 = (91541575221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK)) = q11EdgeS002G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P08LogUp_exact : rup (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK) = q11EdgeS002G035082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogArgument = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33830150392839311912799037503896065026615601 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (33830150392839311912799037503896065026615601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK) = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25396004244882213731232465343880040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464665203537 : Int)-1) * 25396004244882213731232465343880040025000000 < (33830150392839311912799037503896065026615601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6110134643605041249709344150812691346533375 rfl
  have hInt18 : (33830150392839311912799037503896065026615601 : Int) * 1099511627776 ≤ (1464665203537 : Int) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19285869601277172481523121193067348678466624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK)) = N3.frac (1464665203537) 1099511627776 := root129_rup_cert (1464665203537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P08LogUp = N3.frac (1464665203537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464665203537 : Int) * 1099511627776 = (1464665203537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P08LogArgument / pow2z q11EdgeS002G035082P08LogK)) = q11EdgeS002G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P08LogY_exact : logCoordinate q11EdgeS002G035082P08LogDown = q11EdgeS002G035082P08LogY := by
  have hBridge1 : q11EdgeS002G035082P08LogDown = N3.frac (91541575221) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91541575221 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (22822098485 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P08LogDown - (1 : Rat)) = N3.frac (22822098485) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91541575221 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (160261051957 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P08LogDown + (1 : Rat)) = N3.frac (160261051957) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22822098485 : Int) * 68719476736 * (160261051957 : Int) = (22822098485 : Int) * 68719476736 * (160261051957 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P08LogDown - (1 : Rat)) / (q11EdgeS002G035082P08LogDown + (1 : Rat))) = N3.frac (22822098485) (160261051957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P08LogDown = ((q11EdgeS002G035082P08LogDown - (1 : Rat)) / (q11EdgeS002G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P08LogDown = N3.frac (22822098485) (160261051957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt23 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22822098485 : Int) * 160261051957 = (22822098485 : Int) * 160261051957 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P08LogDown = q11EdgeS002G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P08LogH0 : Rat := ((7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532 : Rat) / 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557)
def q11EdgeS002G035082P08LogH1 : Rat := ((101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271 : Rat) / 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493)
def q11EdgeS002G035082P08LogH2 : Rat := ((11913691298098276189693730286273826990439826266333078250682171506228832 : Rat) / 58704470306546553186682273403248007382744574490657817252179154194524785)
def q11EdgeS002G035082P08LogH3 : Rat := ((66352247610728943364083846566167763420125425599 : Rat) / 457135755064582170981432060947555803239436221093)
def q11EdgeS002G035082P08LogH4 : Rat := ((287207286131338142485364 : Rat) / 2542676872662061099455051)
def q11EdgeS002G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P08LogP1 : Rat := ((520848179259039295225 : Rat) / 25683604774364253529849)
def q11EdgeS002G035082P08LogP2 : Rat := ((271282825837456331481870647020664707800625 : Rat) / 659647554205746278472484936432259456333962801)
def q11EdgeS002G035082P08LogP3 : Rat := ((141297165901686192255933806528042740696370358231579459814515625 : Rat) / 16942127072596407846084350188527563458223542421546267605246509147049)
def q11EdgeS002G035082P08LogP4 : Rat := ((73594371594355664538409717955760319993149388743161025250083261657235211724750390625 : Rat) / 435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601)
def q11EdgeS002G035082P08LogP5 : Rat := ((38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625 : Rat) / 11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249)
def q11EdgeS002G035082P08LogP6 : Rat := ((19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625 : Rat) / 287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401)
theorem q11EdgeS002G035082P08LogH6_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 6 0 = q11EdgeS002G035082P08LogH6 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P08LogH5_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 5 1 = q11EdgeS002G035082P08LogH5 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25683604774364253529849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH6)) = q11EdgeS002G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 5 0 q11EdgeS002G035082P08LogH6 q11EdgeS002G035082P08LogH5 q11EdgeS002G035082P08LogH6_exact hBridge32
theorem q11EdgeS002G035082P08LogH4_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 4 2 = q11EdgeS002G035082P08LogH4 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH4 = N3.frac (287207286131338142485364) (2542676872662061099455051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282519652518006788828339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (1 : Int) * (282519652518006788828339 : Int) = (520848179259039295225 : Int) * 25683604774364253529849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH5) = N3.frac (520848179259039295225) (282519652518006788828339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282519652518006788828339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2542676872662061099455051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282519652518006788828339 + (520848179259039295225 : Int) * 9) * (2542676872662061099455051 : Int) = (287207286131338142485364 : Int) * 9 * 282519652518006788828339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH5)) = N3.frac (287207286131338142485364) (2542676872662061099455051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2542676872662061099455051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2542676872662061099455051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287207286131338142485364 : Int) * 2542676872662061099455051 = (287207286131338142485364 : Int) * 2542676872662061099455051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH5)) = q11EdgeS002G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 4 1 q11EdgeS002G035082P08LogH5 q11EdgeS002G035082P08LogH4 q11EdgeS002G035082P08LogH5_exact hBridge32
theorem q11EdgeS002G035082P08LogH3_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 3 3 = q11EdgeS002G035082P08LogH3 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH3 = N3.frac (66352247610728943364083846566167763420125425599) (457135755064582170981432060947555803239436221093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH4 = N3.frac (287207286131338142485364) (2542676872662061099455051) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2542676872662061099455051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65305107866368881568776008706793686177062317299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (287207286131338142485364 : Int) * (65305107866368881568776008706793686177062317299 : Int) = (149591392051437399329691122767725320437586900 : Int) * 25683604774364253529849 * 2542676872662061099455051 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH4) = N3.frac (149591392051437399329691122767725320437586900) (65305107866368881568776008706793686177062317299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65305107866368881568776008706793686177062317299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457135755064582170981432060947555803239436221093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65305107866368881568776008706793686177062317299 + (149591392051437399329691122767725320437586900 : Int) * 7) * (457135755064582170981432060947555803239436221093 : Int) = (66352247610728943364083846566167763420125425599 : Int) * 7 * 65305107866368881568776008706793686177062317299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH4)) = N3.frac (66352247610728943364083846566167763420125425599) (457135755064582170981432060947555803239436221093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457135755064582170981432060947555803239436221093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457135755064582170981432060947555803239436221093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66352247610728943364083846566167763420125425599 : Int) * 457135755064582170981432060947555803239436221093 = (66352247610728943364083846566167763420125425599 : Int) * 457135755064582170981432060947555803239436221093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH4)) = q11EdgeS002G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 3 2 q11EdgeS002G035082P08LogH4 q11EdgeS002G035082P08LogH3 q11EdgeS002G035082P08LogH4_exact hBridge32
theorem q11EdgeS002G035082P08LogH2_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 2 4 = q11EdgeS002G035082P08LogH2 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH2 = N3.frac (11913691298098276189693730286273826990439826266333078250682171506228832) (58704470306546553186682273403248007382744574490657817252179154194524785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH3 = N3.frac (66352247610728943364083846566167763420125425599) (457135755064582170981432060947555803239436221093) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457135755064582170981432060947555803239436221093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11740894061309310637336454680649601476548914898131563450435830838904957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (66352247610728943364083846566167763420125425599 : Int) * (11740894061309310637336454680649601476548914898131563450435830838904957 : Int) = (34559447357793110471455121124845102778182273640302960049268133464775 : Int) * 25683604774364253529849 * 457135755064582170981432060947555803239436221093 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH3) = N3.frac (34559447357793110471455121124845102778182273640302960049268133464775) (11740894061309310637336454680649601476548914898131563450435830838904957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11740894061309310637336454680649601476548914898131563450435830838904957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58704470306546553186682273403248007382744574490657817252179154194524785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11740894061309310637336454680649601476548914898131563450435830838904957 + (34559447357793110471455121124845102778182273640302960049268133464775 : Int) * 5) * (58704470306546553186682273403248007382744574490657817252179154194524785 : Int) = (11913691298098276189693730286273826990439826266333078250682171506228832 : Int) * 5 * 11740894061309310637336454680649601476548914898131563450435830838904957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH3)) = N3.frac (11913691298098276189693730286273826990439826266333078250682171506228832) (58704470306546553186682273403248007382744574490657817252179154194524785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58704470306546553186682273403248007382744574490657817252179154194524785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58704470306546553186682273403248007382744574490657817252179154194524785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11913691298098276189693730286273826990439826266333078250682171506228832 : Int) * 58704470306546553186682273403248007382744574490657817252179154194524785 = (11913691298098276189693730286273826990439826266333078250682171506228832 : Int) * 58704470306546553186682273403248007382744574490657817252179154194524785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH3)) = q11EdgeS002G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 2 3 q11EdgeS002G035082P08LogH3 q11EdgeS002G035082P08LogH2 q11EdgeS002G035082P08LogH3_exact hBridge32
theorem q11EdgeS002G035082P08LogH1_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 1 5 = q11EdgeS002G035082P08LogH1 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH1 = N3.frac (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271) (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH2 = N3.frac (11913691298098276189693730286273826990439826266333078250682171506228832) (58704470306546553186682273403248007382744574490657817252179154194524785) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58704470306546553186682273403248007382744574490657817252179154194524785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (11913691298098276189693730286273826990439826266333078250682171506228832 : Int) * (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) = (1241044884173749502765726166857706757057848710972613644626935654389291977388604267770985440 : Int) * 25683604774364253529849 * 58704470306546553186682273403248007382744574490657817252179154194524785 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH2) = N3.frac (1241044884173749502765726166857706757057848710972613644626935654389291977388604267770985440) (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 + (1241044884173749502765726166857706757057848710972613644626935654389291977388604267770985440 : Int) * 3) * (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) = (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271 : Int) * 3 * 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH2)) = N3.frac (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271) (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271 : Int) * 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 = (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271 : Int) * 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH2)) = q11EdgeS002G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 1 4 q11EdgeS002G035082P08LogH2 q11EdgeS002G035082P08LogH1 q11EdgeS002G035082P08LogH2_exact hBridge32
theorem q11EdgeS002G035082P08LogH0_exact : hsum (q11EdgeS002G035082P08LogY ^ 2) 0 6 = q11EdgeS002G035082P08LogH0 := by
  have hBridge1 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt2 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge6 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge8 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P08LogH0 = N3.frac (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532) (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P08LogH1 = N3.frac (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271) (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493) := rfl
  have hInt19 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520848179259039295225 : Int) * (101757205806956656663151935466332839228112180409745817431977850173182006603389570756128839271 : Int) * (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) = (53000055371040715031230231732110152710155535163058995082890727900007744461613144342114689528466922383057142780975 : Int) * 25683604774364253529849 * 301548482768348721481158627898425397413162995096319611362052743556378143878002899465073561493 := rfl
  have hBridge23 : ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH1) = N3.frac (53000055371040715031230231732110152710155535163058995082890727900007744461613144342114689528466922383057142780975) (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 + (53000055371040715031230231732110152710155535163058995082890727900007744461613144342114689528466922383057142780975 : Int) * 1) * (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) = (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532 : Int) * 1 * 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH1)) = N3.frac (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532) (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532 : Int) * 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 = (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532 : Int) * 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P08LogY ^ 2) * q11EdgeS002G035082P08LogH1)) = q11EdgeS002G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 0 5 q11EdgeS002G035082P08LogH1 q11EdgeS002G035082P08LogH0 q11EdgeS002G035082P08LogH1_exact hBridge32
theorem q11EdgeS002G035082P08LogP0_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P08LogP0 := by
  have hBridge1 : q11EdgeS002G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P08LogP1_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P08LogP1 := by
  have hBridge1 : q11EdgeS002G035082P08LogP1 = N3.frac (520848179259039295225) (25683604774364253529849) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (520848179259039295225 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 1 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP0 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520848179259039295225 : Int) * 25683604774364253529849 = (520848179259039295225 : Int) * 25683604774364253529849 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP0 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 0 q11EdgeS002G035082P08LogP0 q11EdgeS002G035082P08LogP1 q11EdgeS002G035082P08LogP0_exact hBridge19
theorem q11EdgeS002G035082P08LogP2_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P08LogP2 := by
  have hBridge1 : q11EdgeS002G035082P08LogP2 = N3.frac (271282825837456331481870647020664707800625) (659647554205746278472484936432259456333962801) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP1 = N3.frac (520848179259039295225) (25683604774364253529849) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659647554205746278472484936432259456333962801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (520848179259039295225 : Int) * (520848179259039295225 : Int) * (659647554205746278472484936432259456333962801 : Int) = (271282825837456331481870647020664707800625 : Int) * 25683604774364253529849 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP1 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (271282825837456331481870647020664707800625) (659647554205746278472484936432259456333962801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659647554205746278472484936432259456333962801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659647554205746278472484936432259456333962801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271282825837456331481870647020664707800625 : Int) * 659647554205746278472484936432259456333962801 = (271282825837456331481870647020664707800625 : Int) * 659647554205746278472484936432259456333962801 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP1 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 1 q11EdgeS002G035082P08LogP1 q11EdgeS002G035082P08LogP2 q11EdgeS002G035082P08LogP1_exact hBridge19
theorem q11EdgeS002G035082P08LogP3_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P08LogP3 := by
  have hBridge1 : q11EdgeS002G035082P08LogP3 = N3.frac (141297165901686192255933806528042740696370358231579459814515625) (16942127072596407846084350188527563458223542421546267605246509147049) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP2 = N3.frac (271282825837456331481870647020664707800625) (659647554205746278472484936432259456333962801) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (659647554205746278472484936432259456333962801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16942127072596407846084350188527563458223542421546267605246509147049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271282825837456331481870647020664707800625 : Int) * (520848179259039295225 : Int) * (16942127072596407846084350188527563458223542421546267605246509147049 : Int) = (141297165901686192255933806528042740696370358231579459814515625 : Int) * 659647554205746278472484936432259456333962801 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP2 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (141297165901686192255933806528042740696370358231579459814515625) (16942127072596407846084350188527563458223542421546267605246509147049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16942127072596407846084350188527563458223542421546267605246509147049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16942127072596407846084350188527563458223542421546267605246509147049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141297165901686192255933806528042740696370358231579459814515625 : Int) * 16942127072596407846084350188527563458223542421546267605246509147049 = (141297165901686192255933806528042740696370358231579459814515625 : Int) * 16942127072596407846084350188527563458223542421546267605246509147049 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP2 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 2 q11EdgeS002G035082P08LogP2 q11EdgeS002G035082P08LogP3 q11EdgeS002G035082P08LogP2_exact hBridge19
theorem q11EdgeS002G035082P08LogP4_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P08LogP4 := by
  have hBridge1 : q11EdgeS002G035082P08LogP4 = N3.frac (73594371594355664538409717955760319993149388743161025250083261657235211724750390625) (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP3 = N3.frac (141297165901686192255933806528042740696370358231579459814515625) (16942127072596407846084350188527563458223542421546267605246509147049) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (16942127072596407846084350188527563458223542421546267605246509147049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141297165901686192255933806528042740696370358231579459814515625 : Int) * (520848179259039295225 : Int) * (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 : Int) = (73594371594355664538409717955760319993149388743161025250083261657235211724750390625 : Int) * 16942127072596407846084350188527563458223542421546267605246509147049 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP3 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (73594371594355664538409717955760319993149388743161025250083261657235211724750390625) (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73594371594355664538409717955760319993149388743161025250083261657235211724750390625 : Int) * 435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 = (73594371594355664538409717955760319993149388743161025250083261657235211724750390625 : Int) * 435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP3 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 3 q11EdgeS002G035082P08LogP3 q11EdgeS002G035082P08LogP4 q11EdgeS002G035082P08LogP3_exact hBridge19
theorem q11EdgeS002G035082P08LogP5_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P08LogP5 := by
  have hBridge1 : q11EdgeS002G035082P08LogP5 = N3.frac (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625) (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP4 = N3.frac (73594371594355664538409717955760319993149388743161025250083261657235211724750390625) (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73594371594355664538409717955760319993149388743161025250083261657235211724750390625 : Int) * (520848179259039295225 : Int) * (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 : Int) = (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625 : Int) * 435134895769622974720286620344048192515386717310706509901952010903864565480523664451765601 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP4 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625) (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625 : Int) * 11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 = (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625 : Int) * 11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP4 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 4 q11EdgeS002G035082P08LogP4 q11EdgeS002G035082P08LogP5 q11EdgeS002G035082P08LogP4_exact hBridge19
theorem q11EdgeS002G035082P08LogP6_exact : (q11EdgeS002G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P08LogP6 := by
  have hBridge1 : q11EdgeS002G035082P08LogP6 = N3.frac (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625) (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401) := rfl
  have hBridge2 : q11EdgeS002G035082P08LogP5 = N3.frac (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625) (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249) := rfl
  have hBridge3 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hInt4 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge8 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge10 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge9.trans hBridge8
  have hInt11 : (11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38331494448633308703494228083177543510440332621884413193446866952021479673775164953802919751543447265625 : Int) * (520848179259039295225 : Int) * (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 : Int) = (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625 : Int) * 11175832686481180459450596622966473774663583450119348073056366497881245299892149597305054424210111235564604924249 * 25683604774364253529849 := rfl
  have hBridge15 : (q11EdgeS002G035082P08LogP5 * (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625) (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625 : Int) * 287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 = (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625 : Int) * 287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 := rfl
  have hBridge19 : (q11EdgeS002G035082P08LogP5 * (q11EdgeS002G035082P08LogY ^ 2)) = q11EdgeS002G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08LogY ^ 2) 5 q11EdgeS002G035082P08LogP5 q11EdgeS002G035082P08LogP6 q11EdgeS002G035082P08LogP5_exact hBridge19
def q11EdgeS002G035082P08LogPositive : QI := ⟨((157648295967 : Rat) / 549755813888), ((78824147995 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P08LogPositive_exact : logPos q11EdgeS002G035082P08LogArgument q11EdgeS002G035082P08LogK = q11EdgeS002G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P08LogArgument q11EdgeS002G035082P08LogK q11EdgeS002G035082P08LogDown q11EdgeS002G035082P08LogUp q11EdgeS002G035082P08LogY q11EdgeS002G035082P08LogH0 q11EdgeS002G035082P08LogP6 q11EdgeS002G035082P08LogPositive
    q11EdgeS002G035082P08LogDown_exact q11EdgeS002G035082P08LogUp_exact q11EdgeS002G035082P08LogY_exact q11EdgeS002G035082P08LogH0_exact q11EdgeS002G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08LogDown = N3.frac (91541575221) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G035082P08LogUp = N3.frac (1464665203537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P08LogY = N3.frac (22822098485) (160261051957) := rfl
  have hBridge7 : q11EdgeS002G035082P08LogH0 = N3.frac (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532) (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557) := rfl
  have hBridge8 : q11EdgeS002G035082P08LogP6 = N3.frac (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625) (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (91541575221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91541575220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (160261051957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160261051956 rfl
  have hInt15 : (0 : Int) * 160261051957 ≤ (22822098485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22822098485 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22822098485 : Int) * (7797852107102498773430493691447876478552018866095767209710952710931710737286872815274517405506074008629328355285532 : Int) * (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) = (177963348759757994996822428328394639237629164757615626701657011152061238555892973087864248539306302290637271583729481599619020 : Int) * 160261051957 * 7744852051731458058399263459715766325841863330932708214628061983031702992825259670932402715977607086246271212504557 := rfl
  have hBridge21 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0) = N3.frac (177963348759757994996822428328394639237629164757615626701657011152061238555892973087864248539306302290637271583729481599619020) (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (177963348759757994996822428328394639237629164757615626701657011152061238555892973087864248539306302290637271583729481599619020 : Int) * (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) = (355926697519515989993644856656789278475258329515231253403314022304122477111785946175728497078612604581274543167458963199238040 : Int) * 1 * 1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) = N3.frac (355926697519515989993644856656789278475258329515231253403314022304122477111785946175728497078612604581274543167458963199238040) (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46000638382356138481015041595334464632378271300432390360824585434206792502899285059752982334120971695468452361506716596185764022741822537165290757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22822098485 : Int) * (19964889091848631183854791885146687408627828283754028352077890190258836060707296705369251522215764963670357232529453369140625 : Int) * (46000638382356138481015041595334464632378271300432390360824585434206792502899285059752982334120971695468452361506716596185764022741822537165290757 : Int) = (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 160261051957 * 287035669744004128214553459368033247312039989197438376333099545712017870496170544862567829413795364080485712879056866854868825505408401 := rfl
  have hBridge31 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) = N3.frac (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125) (46000638382356138481015041595334464632378271300432390360824585434206792502899285059752982334120971695468452361506716596185764022741822537165290757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (160261051957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22822098485 : Int) * (22822098485 : Int) * (25683604774364253529849 : Int) = (520848179259039295225 : Int) * 160261051957 * 160261051957 := rfl
  have hBridge36 : (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) = N3.frac (520848179259039295225) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082P08LogY ^ 2) = (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogY) := pow_two q11EdgeS002G035082P08LogY
  have hBridge38 : (q11EdgeS002G035082P08LogY ^ 2) = N3.frac (520848179259039295225) (25683604774364253529849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 25683604774364253529849 - (520848179259039295225 : Int) * 1) * (25683604774364253529849 : Int) = (25162756595105214234624 : Int) * 1 * 25683604774364253529849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2)) = N3.frac (25162756595105214234624) (25683604774364253529849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46000638382356138481015041595334464632378271300432390360824585434206792502899285059752982334120971695468452361506716596185764022741822537165290757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (25683604774364253529849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45067772884826041896239412334536082180782707552071661670387410593501736413696061518035695900043370079946750691535224786763156280803907789580664832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25162756595105214234624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 25683604774364253529849 * (45067772884826041896239412334536082180782707552071661670387410593501736413696061518035695900043370079946750691535224786763156280803907789580664832 : Int) = (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 46000638382356138481015041595334464632378271300432390360824585434206792502899285059752982334120971695468452361506716596185764022741822537165290757 * (25162756595105214234624 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))) = N3.frac (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125) (45067772884826041896239412334536082180782707552071661670387410593501736413696061518035695900043370079946750691535224786763156280803907789580664832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45067772884826041896239412334536082180782707552071661670387410593501736413696061518035695900043370079946750691535224786763156280803907789580664832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * (22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 : Int) = (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 1 * 45067772884826041896239412334536082180782707552071661670387410593501736413696061518035695900043370079946750691535224786763156280803907789580664832 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2)))) = N3.frac (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125) (22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G035082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G035082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464665203537 : Int) * 68719476736 - (91541575221 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464665203536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (91541575221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1464665203536 : Int) = (1 : Int) * 1099511627776 * (91541575221 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) / q11EdgeS002G035082P08LogDown) = N3.frac (1) (1464665203536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((355926697519515989993644856656789278475258329515231253403314022304122477111785946175728497078612604581274543167458963199238040 : Int) * 22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 - (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049) * (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) = (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285 : Int) * 1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 * 22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) = N3.frac (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285) (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285 : Int) * 1 + (0 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) * (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) = (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogK : Rat) * L2.lo)) = N3.frac (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285) (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((355926697519515989993644856656789278475258329515231253403314022304122477111785946175728497078612604581274543167458963199238040 : Int) * 22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 + (455640665096271671590376202341996508711213735803502960566603864313102544218931364168053086530744353420497339835919230453742403564453125 : Int) * 1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049) * (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) = (1492682809335789605884289582657137745190303918633305685868106176368590298768690601173056275991303010155826157264036247617975464478282864023152988035 : Int) * 1241198137061813251708490701568040003597813851044299836455228548892860205711361338345314514300135203297445050884706197476268049 * 22533886442413020948119706167268041090391353776035830835193705296750868206848030759017847950021685039973375345767612393381578140401953894790332416 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) = N3.frac (1492682809335789605884289582657137745190303918633305685868106176368590298768690601173056275991303010155826157264036247617975464478282864023152988035) (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464665203536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1492682809335789605884289582657137745190303918633305685868106176368590298768690601173056275991303010155826157264036247617975464478282864023152988035 : Int) * 1464665203536 + (1 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) * (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) = (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 * 1464665203536 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) / q11EdgeS002G035082P08LogDown)) = N3.frac (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371) (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371 : Int) * 1 + (0 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) * (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Int) = (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) / q11EdgeS002G035082P08LogDown)) + ((q11EdgeS002G035082P08LogK : Rat) * L2.hi)) = N3.frac (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371) (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315296591934 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 ≤ (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2535856040651203530410768771164364186000617148306960641352140800168584960728050234518968921334961145834986732700948559583364829168945999159540842496 rfl
  have hInt114 : (1492682809125283618609812070382383939708301531608724939926887808586819313456037225743909985745662484178622265983766476613780780008653873576375644285 : Int) * 1099511627776 < ((315296591934 : Int)+1) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669471727546204308604883353474553305879785573957316281577605123380865595053844870814153955120048098398862972171369903287779721263905350537025945599 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogK : Rat) * L2.lo))) = N3.frac (315296591934) 1099511627776 := root129_rdn_cert (315296591934 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315296591980 : Int)-1) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 < (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3657482183896529249931869315404561873155640373431571668694492532924841943038523402275795722380776573888486503534161374595038007298051530388156710911 rfl
  have hInt118 : (1492682809339343542821980658288169334316140470456153907752993565198452535559157515567343028900524287884994960615063472853913377134768923360876138371 : Int) * 1099511627776 ≤ (315296591980 : Int) * 5205327768197407839015652124638917491880402722264276922929745923549450555781895105333122876455009244233849704872318462871144550432851349696566788096 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1547845584300878589083782809234355618724762348832705254235253390624608612743371703057327154074232670345363201338157088276106543134799819308410077184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) / q11EdgeS002G035082P08LogDown)) + ((q11EdgeS002G035082P08LogK : Rat) * L2.hi))) = N3.frac (315296591980) 1099511627776 := root129_rup_cert (315296591980 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082P08LogPositive.lo = N3.frac (157648295967) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G035082P08LogPositive.hi = N3.frac (78824147995) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315296591934 : Int) * 549755813888 = (157648295967 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogK : Rat) * L2.lo))) = q11EdgeS002G035082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315296591980 : Int) * 274877906944 = (78824147995 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P08LogY * q11EdgeS002G035082P08LogP6) / ((1 : Rat) - (q11EdgeS002G035082P08LogY ^ 2))))) + ((q11EdgeS002G035082P08LogUp - q11EdgeS002G035082P08LogDown) / q11EdgeS002G035082P08LogDown)) + ((q11EdgeS002G035082P08LogK : Rat) * L2.hi))) = q11EdgeS002G035082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082P08LogValue : QI := ⟨((157648295967 : Rat) / 549755813888), ((78824147995 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P08LogValue_exact : logI q11EdgeS002G035082P08LogArgument = q11EdgeS002G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P08LogArgument q11EdgeS002G035082P08LogK q11EdgeS002G035082P08LogPositive q11EdgeS002G035082P08LogValue q11EdgeS002G035082P08LogK_exact q11EdgeS002G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08LogArgument = N3.frac (33830150392839311912799037503896065026615601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (33830150392839311912799037503896065026615601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33830150392839311912799037503896065026615600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P08LogPositive.lo = N3.frac (157648295967) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G035082P08LogPositive.hi = N3.frac (78824147995) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G035082P08LogValue.lo = N3.frac (157648295967) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G035082P08LogValue.hi = N3.frac (78824147995) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157648295967 : Int) * 549755813888 = (157648295967 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G035082P08LogPositive.lo = q11EdgeS002G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78824147995 : Int) * 274877906944 = (78824147995 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G035082P08LogPositive.hi = q11EdgeS002G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P08AtanMagnitude : Rat := ((818109906007214193793 : Rat) / 145283908950000000000)
def q11EdgeS002G035082P08AtanReduced : Rat := ((145283908950000000000 : Rat) / 818109906007214193793)
def q11EdgeS002G035082P08AtanRatio : Rat := ((-236974270207214193793 : Rat) / 3417723532978856775172)
def q11EdgeS002G035082P08AtanDown : Rat := ((-76236700559 : Rat) / 1099511627776)
def q11EdgeS002G035082P08AtanUp : Rat := ((-38118350279 : Rat) / 549755813888)
def q11EdgeS002G035082P08AtanIndex : Nat := 1
theorem q11EdgeS002G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P08AtanArgument = q11EdgeS002G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P08AtanArgument = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (145283908950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145283908949999999999 rfl
  have hInt5 : (0 : Int) * 145283908950000000000 ≤ (818109906007214193793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818109906007214193793 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P08AtanMagnitude = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hInt8 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (818109906007214193793 : Int) * 145283908950000000000 = (818109906007214193793 : Int) * 145283908950000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P08AtanArgument = q11EdgeS002G035082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P08AtanMagnitude = q11EdgeS002G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P08AtanMagnitude = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (145283908950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145283908949999999999 rfl
  have hInt5 : (1 : Int) * 145283908950000000000 < (818109906007214193793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672825997057214193792 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (145283908950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 145283908950000000000 * (818109906007214193793 : Int) = (145283908950000000000 : Int) * 1 * (818109906007214193793 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P08AtanMagnitude) = N3.frac (145283908950000000000) (818109906007214193793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P08AtanReduced = N3.frac (145283908950000000000) (818109906007214193793) := rfl
  have hInt14 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (145283908950000000000 : Int) * 818109906007214193793 = (145283908950000000000 : Int) * 818109906007214193793 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P08AtanMagnitude) = q11EdgeS002G035082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P08AtanIndex_exact : atIdx q11EdgeS002G035082P08AtanReduced = q11EdgeS002G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P08AtanReduced = N3.frac (145283908950000000000) (818109906007214193793) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (818109906007214193793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818109906007214193792 rfl
  have hInt12 : (1 : Int) * 818109906007214193793 ≤ (145283908950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344161365592785806207 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (818109906007214193793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818109906007214193792 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (145283908950000000000 : Int) * 8 < (3 : Int) * 818109906007214193793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1292058446421642581378 rfl
  have hBridge25 : q11EdgeS002G035082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G035082P08AtanIndex]
theorem q11EdgeS002G035082P08AtanRatio_exact : (q11EdgeS002G035082P08AtanReduced - (q11EdgeS002G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P08AtanReduced * ((q11EdgeS002G035082P08AtanIndex : Rat) / 4)) = q11EdgeS002G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P08AtanReduced = N3.frac (145283908950000000000) (818109906007214193793) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G035082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G035082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3272439624028856775172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((145283908950000000000 : Int) * 4 - (1 : Int) * 818109906007214193793) * (3272439624028856775172 : Int) = (-236974270207214193793 : Int) * 818109906007214193793 * 4 := rfl
  have hBridge16 : (q11EdgeS002G035082P08AtanReduced - ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-236974270207214193793) (3272439624028856775172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145283908950000000000 : Int) * (1 : Int) * (818109906007214193793 : Int) = (36320977237500000000 : Int) * 818109906007214193793 * 4 := rfl
  have hBridge22 : (q11EdgeS002G035082P08AtanReduced * ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (36320977237500000000) (818109906007214193793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 818109906007214193793 + (36320977237500000000 : Int) * 1) * (818109906007214193793 : Int) = (854430883244714193793 : Int) * 1 * 818109906007214193793 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P08AtanReduced * ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (854430883244714193793) (818109906007214193793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3272439624028856775172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (818109906007214193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3417723532978856775172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854430883244714193793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-236974270207214193793 : Int) * 818109906007214193793 * (3417723532978856775172 : Int) = (-236974270207214193793 : Int) * 3272439624028856775172 * (854430883244714193793 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P08AtanReduced - ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P08AtanReduced * ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-236974270207214193793) (3417723532978856775172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P08AtanRatio = N3.frac (-236974270207214193793) (3417723532978856775172) := rfl
  have hInt35 : (3417723532978856775172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3417723532978856775172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-236974270207214193793 : Int) * 3417723532978856775172 = (-236974270207214193793 : Int) * 3417723532978856775172 := rfl
  have hBridge38 : ((q11EdgeS002G035082P08AtanReduced - ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P08AtanReduced * ((q11EdgeS002G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P08AtanDown_exact : rdn q11EdgeS002G035082P08AtanRatio = q11EdgeS002G035082P08AtanDown := by
  have hBridge1 : q11EdgeS002G035082P08AtanRatio = N3.frac (-236974270207214193793) (3417723532978856775172) := rfl
  have hInt2 : 0 < (3417723532978856775172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76236700559 : Int) * 3417723532978856775172 ≤ (-236974270207214193793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592926211303204126780 rfl
  have hInt4 : (-236974270207214193793 : Int) * 1099511627776 < ((-76236700559 : Int)+1) * 3417723532978856775172 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2824797321675652648391 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P08AtanRatio) = N3.frac (-76236700559) 1099511627776 := root129_rdn_cert (-76236700559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76236700559 : Int) * 1099511627776 = (-76236700559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P08AtanRatio) = q11EdgeS002G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P08AtanUp_exact : rup q11EdgeS002G035082P08AtanRatio = q11EdgeS002G035082P08AtanUp := by
  have hBridge1 : q11EdgeS002G035082P08AtanRatio = N3.frac (-236974270207214193793) (3417723532978856775172) := rfl
  have hInt2 : 0 < (3417723532978856775172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76236700558 : Int)-1) * 3417723532978856775172 < (-236974270207214193793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592926211303204126779 rfl
  have hInt4 : (-236974270207214193793 : Int) * 1099511627776 ≤ (-76236700558 : Int) * 3417723532978856775172 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2824797321675652648392 rfl
  have hBridge5 : (rup q11EdgeS002G035082P08AtanRatio) = N3.frac (-76236700558) 1099511627776 := root129_rup_cert (-76236700558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P08AtanUp = N3.frac (-38118350279) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76236700558 : Int) * 549755813888 = (-38118350279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P08AtanRatio) = q11EdgeS002G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P08AtanH0 : Rat := ((8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G035082P08AtanH1 : Rat := ((2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G035082P08AtanH2 : Rat := ((1220235998884058946556887409579719696091937613764127932627695021542041163493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G035082P08AtanH3 : Rat := ((144149763688567985539261036419957769437814404937855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G035082P08AtanH4 : Rat := ((13245875705151817243555607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P08AtanP1 : Rat := ((5812034512122630912481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082P08AtanP2 : Rat := ((33779745170104548335170285429239922681575361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082P08AtanP3 : Rat := ((196329044739355386545767415636143466080232495137574306925996980641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082P08AtanP4 : Rat := ((1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082P08AtanP5 : Rat := ((6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082P08AtanP6 : Rat := ((38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082P08AtanH6_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 6 0 = q11EdgeS002G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P08AtanH5_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 5 1 = q11EdgeS002G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5812034512122630912481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH6)) = q11EdgeS002G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 5 0 q11EdgeS002G035082P08AtanH6 q11EdgeS002G035082P08AtanH5 q11EdgeS002G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5bee228b23f9dba : q11EdgeS002G035082P08AtanH4 = N3.frac (13245875705151817243555607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanH4_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 4 2 = q11EdgeS002G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH4 = N3.frac (13245875705151817243555607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5bee228b23f9dba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5812034512122630912481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5812034512122630912481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH5) = N3.frac (-5812034512122630912481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5812034512122630912481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245875705151817243555607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH5)) = N3.frac (13245875705151817243555607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245875705151817243555607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245875705151817243555607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH5)) = q11EdgeS002G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 4 1 q11EdgeS002G035082P08AtanH5 q11EdgeS002G035082P08AtanH4 q11EdgeS002G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8778c1fe4228cc6a : q11EdgeS002G035082P08AtanH3 = N3.frac (144149763688567985539261036419957769437814404937855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanH3_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 3 3 = q11EdgeS002G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH3 = N3.frac (144149763688567985539261036419957769437814404937855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8778c1fe4228cc6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH4 = N3.frac (13245875705151817243555607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5bee228b23f9dba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5812034512122630912481 : Int) * (13245875705151817243555607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-76985486741629051843394574136321358303273830967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH4) = N3.frac (-76985486741629051843394574136321358303273830967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-76985486741629051843394574136321358303273830967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144149763688567985539261036419957769437814404937855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH4)) = N3.frac (144149763688567985539261036419957769437814404937855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144149763688567985539261036419957769437814404937855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144149763688567985539261036419957769437814404937855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH4)) = q11EdgeS002G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 3 2 q11EdgeS002G035082P08AtanH4 q11EdgeS002G035082P08AtanH3 q11EdgeS002G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1e87827aea4421a : q11EdgeS002G035082P08AtanH2 = N3.frac (1220235998884058946556887409579719696091937613764127932627695021542041163493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanH2_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 2 4 = q11EdgeS002G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH2 = N3.frac (1220235998884058946556887409579719696091937613764127932627695021542041163493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1e87827aea4421a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH3 = N3.frac (144149763688567985539261036419957769437814404937855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8778c1fe4228cc6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5812034512122630912481 : Int) * (144149763688567985539261036419957769437814404937855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-837803401472278768867551687024567075301745354135201070115615190748868255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH3) = N3.frac (-837803401472278768867551687024567075301745354135201070115615190748868255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-837803401472278768867551687024567075301745354135201070115615190748868255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220235998884058946556887409579719696091937613764127932627695021542041163493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH3)) = N3.frac (1220235998884058946556887409579719696091937613764127932627695021542041163493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220235998884058946556887409579719696091937613764127932627695021542041163493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220235998884058946556887409579719696091937613764127932627695021542041163493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH3)) = q11EdgeS002G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 2 3 q11EdgeS002G035082P08AtanH3 q11EdgeS002G035082P08AtanH2 q11EdgeS002G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ad50488e39d5df0 : q11EdgeS002G035082P08AtanH1 = N3.frac (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanH1_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 1 5 = q11EdgeS002G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH1 = N3.frac (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad50488e39d5df0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH2 = N3.frac (1220235998884058946556887409579719696091937613764127932627695021542041163493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1e87827aea4421a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5812034512122630912481 : Int) * (1220235998884058946556887409579719696091937613764127932627695021542041163493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7092053738448582738016309842116873005184434343192000091258595065696281033689431929998409495256133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH2) = N3.frac (-7092053738448582738016309842116873005184434343192000091258595065696281033689431929998409495256133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7092053738448582738016309842116873005184434343192000091258595065696281033689431929998409495256133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH2)) = N3.frac (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH2)) = q11EdgeS002G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 1 4 q11EdgeS002G035082P08AtanH2 q11EdgeS002G035082P08AtanH1 q11EdgeS002G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8bd7c241eca4bda : q11EdgeS002G035082P08AtanH0 = N3.frac (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanH0_exact : hsum (-q11EdgeS002G035082P08AtanDown ^ 2) 0 6 = q11EdgeS002G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge8 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (-5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P08AtanH0 = N3.frac (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8bd7c241eca4bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P08AtanH1 = N3.frac (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad50488e39d5df0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5812034512122630912481 : Int) * (2459972972750202562428233760783715819360939288978741949197574461968967502242950403346522800916489147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14297447816513081578150684629186667182888214276895215994375159951495001698065662269659799236233551239352302231175543343707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH1) = N3.frac (-14297447816513081578150684629186667182888214276895215994375159951495001698065662269659799236233551239352302231175543343707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14297447816513081578150684629186667182888214276895215994375159951495001698065662269659799236233551239352302231175543343707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH1)) = N3.frac (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P08AtanDown ^ 2)) * q11EdgeS002G035082P08AtanH1)) = q11EdgeS002G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P08AtanDown ^ 2) 0 5 q11EdgeS002G035082P08AtanH1 q11EdgeS002G035082P08AtanH0 q11EdgeS002G035082P08AtanH1_exact hBridge33
theorem q11EdgeS002G035082P08AtanP0_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4edd2c8cab2e68d : q11EdgeS002G035082P08AtanP1 = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP1_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP1 = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4edd2c8cab2e68d
  have hBridge2 : q11EdgeS002G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP0 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5812034512122630912481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5812034512122630912481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP0 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 0 q11EdgeS002G035082P08AtanP0 q11EdgeS002G035082P08AtanP1 q11EdgeS002G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_50a9fa85c59dc86d : q11EdgeS002G035082P08AtanP2 = N3.frac (33779745170104548335170285429239922681575361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP2_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP2 = N3.frac (33779745170104548335170285429239922681575361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50a9fa85c59dc86d
  have hBridge2 : q11EdgeS002G035082P08AtanP1 = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4edd2c8cab2e68d
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5812034512122630912481 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33779745170104548335170285429239922681575361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP1 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (33779745170104548335170285429239922681575361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33779745170104548335170285429239922681575361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33779745170104548335170285429239922681575361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP1 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 1 q11EdgeS002G035082P08AtanP1 q11EdgeS002G035082P08AtanP2 q11EdgeS002G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9012cdd5021a34be : q11EdgeS002G035082P08AtanP3 = N3.frac (196329044739355386545767415636143466080232495137574306925996980641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP3_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP3 = N3.frac (196329044739355386545767415636143466080232495137574306925996980641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9012cdd5021a34be
  have hBridge2 : q11EdgeS002G035082P08AtanP2 = N3.frac (33779745170104548335170285429239922681575361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50a9fa85c59dc86d
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33779745170104548335170285429239922681575361 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (196329044739355386545767415636143466080232495137574306925996980641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP2 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (196329044739355386545767415636143466080232495137574306925996980641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196329044739355386545767415636143466080232495137574306925996980641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (196329044739355386545767415636143466080232495137574306925996980641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP2 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 2 q11EdgeS002G035082P08AtanP2 q11EdgeS002G035082P08AtanP3 q11EdgeS002G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e976f45b8441d0a : q11EdgeS002G035082P08AtanP4 = N3.frac (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP4_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP4 = N3.frac (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e976f45b8441d0a
  have hBridge2 : q11EdgeS002G035082P08AtanP3 = N3.frac (196329044739355386545767415636143466080232495137574306925996980641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9012cdd5021a34be
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196329044739355386545767415636143466080232495137574306925996980641 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP3 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP3 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 3 q11EdgeS002G035082P08AtanP3 q11EdgeS002G035082P08AtanP4 q11EdgeS002G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ea064fa986b82f3 : q11EdgeS002G035082P08AtanP5 = N3.frac (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP5_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP5 = N3.frac (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ea064fa986b82f3
  have hBridge2 : q11EdgeS002G035082P08AtanP4 = N3.frac (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e976f45b8441d0a
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1141071183757201561140010911066164188289470083052699043053723214380564050068656722280321 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP4 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP4 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 4 q11EdgeS002G035082P08AtanP4 q11EdgeS002G035082P08AtanP5 q11EdgeS002G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_008f7b16c7bbc769 : q11EdgeS002G035082P08AtanP6 = N3.frac (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanP6_exact : (q11EdgeS002G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P08AtanP6 = N3.frac (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_008f7b16c7bbc769
  have hBridge2 : q11EdgeS002G035082P08AtanP5 = N3.frac (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ea064fa986b82f3
  have hBridge3 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76236700559 : Int) * (-76236700559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5812034512122630912481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P08AtanDown ^ 2) = (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanDown) := pow_two q11EdgeS002G035082P08AtanDown
  have hBridge10 : (q11EdgeS002G035082P08AtanDown ^ 2) = N3.frac (5812034512122630912481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6631945100785479902355941932570746226419206223868295563826316529734966543509429790025409334989542367299586401 : Int) * (5812034512122630912481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P08AtanP5 * (q11EdgeS002G035082P08AtanDown ^ 2)) = N3.frac (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P08AtanP5 * (q11EdgeS002G035082P08AtanDown ^ 2)) = q11EdgeS002G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P08AtanDown ^ 2) 5 q11EdgeS002G035082P08AtanP5 q11EdgeS002G035082P08AtanP6 q11EdgeS002G035082P08AtanP5_exact hBridge19
def q11EdgeS002G035082P08AtanSeries : QI := ⟨((-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671 : Rat) / (45045 * 2 ^ 520)), ((-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G035082P08AtanShifted : QI := ⟨((2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G035082P08AtanPositive : QI := ⟨((20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G035082P08AtanValue : QI := ⟨((1533866817367 : Rat) / 1099511627776), ((1533866817369 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0a9b428db5630ef3 : q11EdgeS002G035082P08AtanSeries.lo = N3.frac (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3efc9c70c0482b57 : q11EdgeS002G035082P08AtanSeries.hi = N3.frac (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanSeries_exact : atser q11EdgeS002G035082P08AtanRatio = q11EdgeS002G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P08AtanRatio q11EdgeS002G035082P08AtanDown q11EdgeS002G035082P08AtanUp q11EdgeS002G035082P08AtanH0 q11EdgeS002G035082P08AtanP6 q11EdgeS002G035082P08AtanSeries
    q11EdgeS002G035082P08AtanDown_exact q11EdgeS002G035082P08AtanUp_exact q11EdgeS002G035082P08AtanH0_exact q11EdgeS002G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08AtanDown = N3.frac (-76236700559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P08AtanUp = N3.frac (-38118350279) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082P08AtanH0 = N3.frac (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8bd7c241eca4bda
  have hBridge7 : q11EdgeS002G035082P08AtanP6 = N3.frac (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_008f7b16c7bbc769
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-76236700559 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76236700558 rfl
  have hBridge11 : q11EdgeS002G035082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-76236700559 : Int) * (8933198379754625181579609246361249477369542357876364255963859510461849008590289077122061349879444034686052188654394521204133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-681037569911497327863365672735070236747317047724287196925527587425024310661368887087803048623586505621759370280291652252489663634210347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) = N3.frac (-681037569911497327863365672735070236747317047724287196925527587425024310661368887087803048623586505621759370280291652252489663634210347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G035082P08AtanDown) = N3.frac (76236700559) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-76236700559) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (76236700559 : Int) * (38545093808267808980208345530630549890385593936600606648031733891213925335884687853391160375065009576756679387032428448248528770881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) = N3.frac (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat)) = N3.frac (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-681037569911497327863365672735070236747317047724287196925527587425024310661368887087803048623586505621759370280291652252489663634210347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) - (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat))) = N3.frac (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-681037569911497327863365672735070236747317047724287196925527587425024310661368887087803048623586505621759370280291652252489663634210347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2938550774679477911703154795651487194450836797991986479403740003394047906842824445232166386211377265261666292832358915231716115917951115622479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10703210731116948731769309148779494925164755672036104524832012906045601622177942846311850285710677427841279754683667707572086307061924694165024750829785920150201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) + (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat))) = N3.frac (-10703210731116948731769309148779494925164755672036104524832012906045601622177942846311850285710677427841279754683667707572086307061924694165024750829785920150201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38118350279 : Int) * 1099511627776 - (-76236700559 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G035082P08AtanUp - q11EdgeS002G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10703210731116948731769309148779494925164755672036104524832012906045601622177942846311850285710677427841279754683667707572086307061924694165024750829785920150201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) + (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P08AtanUp - q11EdgeS002G035082P08AtanDown)) = N3.frac (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G035082P08AtanSeries.lo = N3.frac (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a9b428db5630ef3
  have hBridge53 : q11EdgeS002G035082P08AtanSeries.hi = N3.frac (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3efc9c70c0482b57
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) - (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat))) = q11EdgeS002G035082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G035082P08AtanDown * q11EdgeS002G035082P08AtanH0) + (((-q11EdgeS002G035082P08AtanDown) * q11EdgeS002G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P08AtanUp - q11EdgeS002G035082P08AtanDown)) = q11EdgeS002G035082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_27093ff0b8cbec91 : q11EdgeS002G035082P08AtanShifted.lo = N3.frac (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1ceb704bedd9a91 : q11EdgeS002G035082P08AtanShifted.hi = N3.frac (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanShifted_exact : atanS q11EdgeS002G035082P08AtanReduced = q11EdgeS002G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P08AtanReduced q11EdgeS002G035082P08AtanRatio q11EdgeS002G035082P08AtanIndex q11EdgeS002G035082P08AtanSeries q11EdgeS002G035082P08AtanShifted
    q11EdgeS002G035082P08AtanIndex_exact q11EdgeS002G035082P08AtanRatio_exact q11EdgeS002G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G035082P08AtanSeries.lo = N3.frac (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a9b428db5630ef3
  have hBridge9 : q11EdgeS002G035082P08AtanSeries.hi = N3.frac (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3efc9c70c0482b57
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10703210731116969095926177677561423028027489536842362069131022990511903890096166367063844706484082886754336199528115970919495635309207249957708062231017183929671 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G035082P08AtanSeries.lo) = N3.frac (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10703210730976329568320325278716910877948722495793658921495669280555150896931617976336713943352358239428784758842773303459722545733599240100551210018164079172281 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G035082P08AtanSeries.hi) = N3.frac (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G035082P08AtanShifted.lo = N3.frac (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27093ff0b8cbec91
  have hBridge21 : q11EdgeS002G035082P08AtanShifted.hi = N3.frac (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ceb704bedd9a91
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G035082P08AtanSeries.lo) = q11EdgeS002G035082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G035082P08AtanSeries.hi) = q11EdgeS002G035082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G035082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7388ff419d039b4 : q11EdgeS002G035082P08AtanPositive.lo = N3.frac (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6da86e8a131b24a : q11EdgeS002G035082P08AtanPositive.hi = N3.frac (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P08AtanPositive_exact : atanP q11EdgeS002G035082P08AtanMagnitude = q11EdgeS002G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P08AtanMagnitude q11EdgeS002G035082P08AtanReduced q11EdgeS002G035082P08AtanShifted q11EdgeS002G035082P08AtanPositive
    q11EdgeS002G035082P08AtanReduced_exact q11EdgeS002G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08AtanMagnitude = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (145283908950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145283908949999999999 rfl
  have hInt7 : (1 : Int) * 145283908950000000000 < (818109906007214193793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672825997057214193792 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P08AtanShifted.lo = N3.frac (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27093ff0b8cbec91
  have hBridge24 : q11EdgeS002G035082P08AtanShifted.hi = N3.frac (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ceb704bedd9a91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2591469728690910927935455788877409300245353811068196438877060679931487163820875829572729151594514243613891993440542291060303992890888592480646347334554781389993299370623941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P08AtanShifted.hi) = N3.frac (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2591469728677498497371044891675385272927340928592980097371318089689892068631712431092681586532194291202868649429336819269158153016407652128450701796005325654030679865278284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P08AtanShifted.lo) = N3.frac (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P08AtanPositive.lo = N3.frac (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7388ff419d039b4
  have hBridge46 : q11EdgeS002G035082P08AtanPositive.hi = N3.frac (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6da86e8a131b24a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P08AtanShifted.hi) = q11EdgeS002G035082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P08AtanShifted.lo) = q11EdgeS002G035082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P08AtanValue_exact : atanI q11EdgeS002G035082P08AtanArgument = q11EdgeS002G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P08AtanArgument q11EdgeS002G035082P08AtanMagnitude q11EdgeS002G035082P08AtanPositive q11EdgeS002G035082P08AtanValue
    q11EdgeS002G035082P08AtanMagnitude_exact q11EdgeS002G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08AtanArgument = N3.frac (818109906007214193793) (145283908950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (145283908950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145283908949999999999 rfl
  have hInt7 : (0 : Int) * 145283908950000000000 ≤ (818109906007214193793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818109906007214193793 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P08AtanPositive.lo = N3.frac (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7388ff419d039b4
  have hBridge10 : q11EdgeS002G035082P08AtanPositive.hi = N3.frac (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6da86e8a131b24a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1533866817367 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112247304136374652117444660550925437252199671611914255333933517888541122028983049755313918079742067058995130086753918443006946689773594284337152121875267272957197164899991552 rfl
  have hInt13 : (20569903249769586002037512838987989156684079002863730119010721646741129990363825823035876796105373107872784832557310803349925222568843502926457424644060162753491620361522070377 : Int) * 1099511627776 < ((1533866817367 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14632740689131796401356968328808994943907664424789071088893552449700493563875873482716376212802293208827173938565840421418012185421167158724381200404468924727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P08AtanPositive.lo) = N3.frac (1533866817367) 1099511627776 := root129_rdn_cert (1533866817367 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1533866817369 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114382754237632345832386294962723903641260335059677836857177659643635241881438565399169992973314653088080998642247250977953552638596340773139325519206336413317128443444330495 rfl
  have hInt17 : (20569903249782998432675648676156354039269463950285746062422263557464730012274126651353869534597217342946166627222926451520501907786587414977958165843164322254497831629499448471 : Int) * 1099511627776 ≤ (1533866817369 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14630605239030538707642026694397196477518603761341307507370308307945399444023417967072520137908720622798088070010347088883065579472344412235579027007137855586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G035082P08AtanPositive.hi) = N3.frac (1533866817369) 1099511627776 := root129_rup_cert (1533866817369 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P08AtanValue.lo = N3.frac (1533866817367) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P08AtanValue.hi = N3.frac (1533866817369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1533866817367 : Int) * 1099511627776 = (1533866817367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P08AtanPositive.lo) = q11EdgeS002G035082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1533866817369 : Int) * 1099511627776 = (1533866817369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P08AtanPositive.hi) = q11EdgeS002G035082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P08 : EV := ⟨⟨((-380390202621 : Rat) / 549755813888), ((-760780405215 : Rat) / 1099511627776)⟩, ⟨((157648295967 : Rat) / 1099511627776), ((78824147995 : Rat) / 549755813888)⟩, ⟨((1533866817367 : Rat) / 1099511627776), ((1533866817369 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P08AtU_exact : edge q11EdgeS002G035082P08U q11EdgeS002G035082Y = q11EdgeS002G035082P08 := by
  refine q11Edge082_exact q11EdgeS002G035082P08U q11EdgeS002G035082Y q11EdgeS002G035082P08LogArgument q11EdgeS002G035082P08AtanArgument q11EdgeS002G035082P08LogValue q11EdgeS002G035082P08AtanValue q11EdgeS002G035082P08
    q11EdgeS002G035082P08LogArgument_exact q11EdgeS002G035082P08AtanArgument_exact q11EdgeS002G035082P08LogValue_exact q11EdgeS002G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P08U = N3.frac (5726769342050499356551) (5039444834987502245000) := rfl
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
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (5726769342050499356551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5726769342050499356551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P08LogValue.lo = N3.frac (157648295967) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G035082P08LogValue.hi = N3.frac (78824147995) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157648295967 : Int) * (1099511627776 : Int) = (157648295967 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) = N3.frac (157648295967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78824147995 : Int) * (549755813888 : Int) = (78824147995 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) = N3.frac (78824147995) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P08AtanValue.lo = N3.frac (1533866817367) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P08AtanValue.hi = N3.frac (1533866817369) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157648295967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941863331809 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941863331809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5726769342050499356551 : Int) * (-941863331809 : Int) * (5540928193604464310016404357120000 : Int) = (-5393834053005318091893335510830759 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5393834053005318091893335510830759) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1533866817367 : Int) * (8657700302506975484400631808 : Int) = (2437379951953772729910234375 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.lo) = N3.frac (2437379951953772729910234375) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5393834053005318091893335510830759 : Int) * 8657700302506975484400631808 + (2437379951953772729910234375 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (-3833910883754903544750785510830759 : Int) * 5540928193604464310016404357120000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.lo)) = N3.frac (-3833910883754903544750785510830759) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78824147995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470931665893 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470931665893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5726769342050499356551 : Int) * (-470931665893 : Int) * (2770464096802232155008202178560000 : Int) = (-2696917026436801198513087012815043 : Int) * 5039444834987502245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2696917026436801198513087012815043) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1533866817369 : Int) * (8657700302506975484400631808 : Int) = (2437379951956950815418515625 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.hi) = N3.frac (2437379951956950815418515625) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2696917026436801198513087012815043 : Int) * 8657700302506975484400631808 + (2437379951956950815418515625 : Int) * 2770464096802232155008202178560000) * (2770464096802232155008202178560000 : Int) = (-1916955441810576937579162012815043 : Int) * 2770464096802232155008202178560000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.hi)) = N3.frac (-1916955441810576937579162012815043) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-760780405242 : Int) * 5540928193604464310016404357120000 ≤ (-3833910883754903544750785510830759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750678923797389209324581883478016 rfl
  have hInt80 : (-3833910883754903544750785510830759 : Int) * 1099511627776 < ((-760780405242 : Int)+1) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3790249269807075100691822473641983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.lo))) = N3.frac (-760780405242) 1099511627776 := root129_rdn_cert (-760780405242 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2770464096802232155008202178560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-760780405215 : Int)-1) * 2770464096802232155008202178560000 < (-1916955441810576937579162012815043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372931409095407640238286419525631 rfl
  have hInt84 : (-1916955441810576937579162012815043 : Int) * 1099511627776 ≤ (-760780405215 : Int) * 2770464096802232155008202178560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397532687706824514769915759034368 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.hi))) = N3.frac (-760780405215) 1099511627776 := root129_rup_cert (-760780405215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P08.g.lo = N3.frac (-380390202621) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-760780405242 : Int) * 549755813888 = (-380390202621 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.lo))) = q11EdgeS002G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P08.g.hi = N3.frac (-760780405215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-760780405215 : Int) * 1099511627776 = (-760780405215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P08AtanValue.hi))) = q11EdgeS002G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P08.l.lo = N3.frac (157648295967) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157648295967 : Int) * 1099511627776 = (157648295967 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.lo) = q11EdgeS002G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P08.l.hi = N3.frac (78824147995) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78824147995 : Int) * 549755813888 = (78824147995 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P08LogValue.hi) = q11EdgeS002G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P08.a.lo = N3.frac (1533866817367) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1533866817367 : Int) * 1099511627776 = (1533866817367 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P08AtanValue.lo = q11EdgeS002G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P08.a.hi = N3.frac (1533866817369) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1533866817369 : Int) * 1099511627776 = (1533866817369 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P08AtanValue.hi = q11EdgeS002G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P08_exact : edge (q11EdgeS002G035082X - pinnedEdge 8) q11EdgeS002G035082Y = q11EdgeS002G035082P08 := by
  rw [q11EdgeS002G035082P08U_exact]
  exact q11EdgeS002G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
